import FormalConjectures.ErdosProblems.«151»

/-! Transfer of a finite certificate on a triangle-free base to all host supergraphs. -/
namespace Erdos151.Containment
open Finset SimpleGraph
open scoped Classical

variable {n : ℕ}
local notation "V" => Fin n

/-- An edge is bare if it belongs to no triangle of the host. -/
def Bare (G : SimpleGraph V) (x y : V) :=
  G.Adj x y ∧ ¬ ∃ z, G.Adj x z ∧ G.Adj y z

private theorem bare_symm {G : SimpleGraph V} {x y : V} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,h1,h2⟩ => h.2 ⟨z,h2,h1⟩⟩

/-- A set avoiding all triangles and all bare edges contains no maximal nontrivial clique. -/
theorem free_of_avoidance (G : SimpleGraph V) (I : Finset V)
    (tri : ∀ x ∈ I, ∀ y ∈ I, ∀ z ∈ I, G.Adj x y → G.Adj x z → ¬ G.Adj y z)
    (edges : ∀ x ∈ I, ∀ y ∈ I, ¬ Bare G x y) : G.IsCliqueTransversal Iᶜ := by
  intro K hk
  by_contra! h
  have sub {x} (hx : x ∈ K) : x ∈ I := by simpa using h x hx
  obtain ⟨x,hx,y,hy,xy⟩ := one_lt_card.mp hk.2
  have e := hk.1.1 hx hy xy
  have pair (w : V) (hw : w ∈ K) : w = x ∨ w = y := by
    by_contra! hn
    exact tri x (sub hx) y (sub hy) w (sub hw) e
      (hk.1.1 hx hw hn.1.symm) (hk.1.1 hy hw hn.2.symm)
  apply edges x (sub hx) y (sub hy)
  refine ⟨e, ?_⟩
  rintro ⟨z,xz,yz⟩
  have hc : G.IsClique (↑(insert z K) : Set V) := by
    rw [coe_insert]
    exact hk.1.1.insert (fun w hw _ => (pair w hw).elim (fun eq => eq ▸ xz.symm) (fun eq => eq ▸ yz.symm))
  exact (pair z (hk.1.2 hc (subset_insert _ _) (mem_insert_self _ _))).elim xz.ne.symm yz.ne.symm

private theorem neighbor_bound (G : SimpleGraph V) (v : V) :
    cliqueTransversalNumber G ≤ n - G.degree v := by
  let N := G.neighborFinset v
  have hit : G.IsCliqueTransversal Nᶜ := by
    intro K hk
    by_contra! hn
    have extend (w : V) (hw : w ∈ K) : G.Adj v w := by
      have : w ∈ N := by simpa using hn w hw
      exact (G.mem_neighborFinset _ _).mp this
    have hc : G.IsClique (↑(insert v K) : Set V) := by
      rw [coe_insert]
      exact hk.1.1.insert (fun w hw _ => extend w hw)
    exact G.irrefl (extend v (hk.1.2 hc (subset_insert _ _) (mem_insert_self _ _)))
  exact Nat.sInf_le ⟨Nᶜ,hit,by rw [card_compl,Fintype.card_fin]; rfl⟩

private theorem degree_one {B G : SimpleGraph V} (sub : B ≤ G) {x y : V}
    (gy : G.Adj x y) (by' : ¬ B.Adj x y) : B.degree x + 1 ≤ G.degree x := by
  have inc : insert y (B.neighborFinset x) ⊆ G.neighborFinset x := by
    intro w hw
    rcases mem_insert.mp hw with rfl | h
    · exact (G.mem_neighborFinset _ _).mpr gy
    · exact (G.mem_neighborFinset _ _).mpr (sub ((B.mem_neighborFinset _ _).mp h))
  simpa [card_insert_of_notMem, by'] using card_le_card inc

private theorem degree_two {B G : SimpleGraph V} (sub : B ≤ G) {x y z : V}
    (ne : y ≠ z) (gy : G.Adj x y) (by' : ¬ B.Adj x y) (gz : G.Adj x z) (bz : ¬ B.Adj x z) :
    B.degree x + 2 ≤ G.degree x := by
  have inc : insert y (insert z (B.neighborFinset x)) ⊆ G.neighborFinset x := by
    intro w hw
    rcases mem_insert.mp hw with rfl | h
    · exact (G.mem_neighborFinset _ _).mpr gy
    rcases mem_insert.mp h with rfl | h
    · exact (G.mem_neighborFinset _ _).mpr gz
    · exact (G.mem_neighborFinset _ _).mpr (sub ((B.mem_neighborFinset _ _).mp h))
  simpa [card_insert_of_notMem, ne, by', bz, Nat.add_assoc] using card_le_card inc

/-- The base has an isolated vertex v. All the tests below depend only on the
base, so one finite verification applies to every possible host graph. -/
def Test (B : SimpleGraph V) (v : V) (s : ℕ) : Prop :=
  ∀ A : Finset V, v ∉ A → B.IsIndepSet (A : Set V) → (∀ x ∈ A, B.degree x < s) →
    ∃ S : Finset V, v ∉ S ∧ S.card = s ∧ B.IsIndepSet (S : Set V) ∧ Disjoint S A ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → B.degree x + 2 ≤ s → ¬ B.degree y + 2 ≤ s) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → B.degree x < s → B.degree y < s →
        ∃ z, B.Adj x z ∧ B.Adj y z)

/-- The certificate gives a numeric bound even for hosts with four-cliques. -/
theorem bound_of_test (B G : SimpleGraph V) (sub : B ≤ G) (v : V)
    (iso : ∀ x, ¬ B.Adj v x) (s : ℕ) (test : Test B v s) :
    G.cliqueTransversalNumber ≤ n - (s+1) := by
  by_cases high : ∃ x, s+1 ≤ G.degree x
  · obtain ⟨x,hx⟩ := high
    exact (neighbor_bound G x).trans (Nat.sub_le_sub_left hx n)
  push Not at high
  let A := univ.filter (Bare G v)
  have memA (x : V) : x ∈ A ↔ Bare G v x := by simp [A]
  have off (x : V) : ¬ B.Adj x v := fun e => iso x e.symm
  have aind : B.IsIndepSet (A : Set V) := by
    intro x hx y hy _ e
    exact ((memA x).mp hx).2 ⟨y,((memA y).mp hy).1,sub e⟩
  obtain ⟨S,hv,sz,ind,dis,sparse,safe⟩ := test A (fun h => ((memA v).mp h).1.ne rfl) aind (by
    intro x hx
    have h := degree_one sub ((memA x).mp hx).1.symm (off x)
    have := high x
    omega)
  let I := insert v S
  have ii : B.IsIndepSet (I : Set V) := by
    intro x hx y hy ne xy
    rcases mem_insert.mp hx with rfl | hx
    · exact iso _ xy
    rcases mem_insert.mp hy with rfl | hy
    · exact off _ xy
    exact ind hx hy ne xy
  have two {x y z : V} (hx : x ∈ I) (hy : y ∈ I) (hz : z ∈ I) (ne : y ≠ z)
      (xy : G.Adj x y) (xz : G.Adj x z) : B.degree x + 2 ≤ s := by
    have h := degree_two sub ne xy (ii hx hy xy.ne) xz (ii hx hz xz.ne)
    have := high x
    omega
  have hit : G.IsCliqueTransversal Iᶜ := by
    apply free_of_avoidance
    · intro x hx y hy z hz xy xz yz
      have dx := two hx hy hz yz.ne xy xz
      have dy := two hy hx hz xz.ne xy.symm yz
      have dz := two hz hx hy xy.ne xz.symm yz.symm
      rcases mem_insert.mp hx with rfl | xs
      · exact sparse y ((mem_insert.mp hy).resolve_left xy.ne.symm)
          z ((mem_insert.mp hz).resolve_left xz.ne.symm) yz.ne dy dz
      rcases mem_insert.mp hy with rfl | ys
      · exact sparse x xs z ((mem_insert.mp hz).resolve_left yz.ne.symm) xz.ne dx dz
      exact sparse x xs y ys xy.ne dx dy
    · intro x hx y hy e
      rcases mem_insert.mp hx with rfl | xs
      · exact disjoint_left.mp dis ((mem_insert.mp hy).resolve_left e.1.ne.symm) ((memA y).mpr e)
      rcases mem_insert.mp hy with rfl | ys
      · exact disjoint_left.mp dis xs ((memA x).mpr (bare_symm e))
      have dx := degree_one sub e.1 (ii hx hy e.1.ne)
      have dy := degree_one sub e.1.symm (ii hy hx e.1.ne.symm)
      obtain ⟨z,xz,yz⟩ := safe x xs y ys e.1.ne (by have := high x; omega) (by have := high y; omega)
      exact e.2 ⟨z,sub xz,sub yz⟩
  exact Nat.sInf_le ⟨Iᶜ,hit,by simp [I,card_compl,hv,sz]; omega⟩


/-- If any triangle of G contains a base vertex with degree at least H(n)-2,
the bound holds. In particular, at most two vertices may fall below that
threshold. Here the comparison graph spans the same vertex set as the host. -/
theorem bound_of_triangle_degrees (B G : SimpleGraph V) (sub : B ≤ G) (triB : B.CliqueFree 3)
    (cover : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z →
      H n ≤ B.degree x + 2 ∨ H n ≤ B.degree y + 2 ∨ H n ≤ B.degree z + 2) :
    G.cliqueTransversalNumber ≤ n - H n := by
  by_cases high : ∃ x, H n ≤ G.degree x
  · obtain ⟨x,hx⟩ := high
    exact (neighbor_bound G x).trans (Nat.sub_le_sub_left hx n)
  push Not at high
  let F : SimpleGraph V := {
    Adj := fun x y => B.Adj x y ∨ Bare G x y
    symm := ⟨fun _ _ h => h.elim (fun e => Or.inl e.symm) (fun e => Or.inr (bare_symm e))⟩
    loopless := ⟨fun x h => h.elim (fun e => e.ne rfl) (fun e => e.1.ne rfl)⟩ }
  have fg : F ≤ G := fun _ _ e => e.elim (fun a => sub a) (fun a => a.1)
  have triF : F.CliqueFree 3 := by
    intro K hK
    obtain ⟨x,y,z,xy,xz,yz,rfl⟩ := is3Clique_iff.mp hK
    have baseEdge {a b c : V} (ab : F.Adj a b) (ac : F.Adj a c) (bc : F.Adj b c) : B.Adj a b :=
      ab.elim id (fun e => False.elim (e.2 ⟨c,fg ac,fg bc⟩))
    exact triB _ (is3Clique_triple_iff.mpr
      ⟨baseEdge xy xz yz,baseEdge xz xy yz.symm,baseEdge yz xy.symm xz.symm⟩)
  have zero : 0 ∈ {k | ∀ Q : SimpleGraph V, Q.CliqueFree 3 → ∃ t, Q.IsNIndepSet k t} :=
    fun _ _ => ⟨∅, by simp [isNIndepSet_iff]⟩
  have att : H n ∈ {k | ∀ Q : SimpleGraph V, Q.CliqueFree 3 → ∃ t, Q.IsNIndepSet k t} :=
    Nat.sSup_mem ⟨0,zero⟩ ⟨n, fun k hk => by
      obtain ⟨t,ht⟩ := hk F triF
      simpa [ht.card_eq] using t.card_le_univ⟩
  obtain ⟨I,hi⟩ := att F triF
  have bInd : B.IsIndepSet (I : Set V) := fun _ hx _ hy ne e => hi.isIndepSet hx hy ne (Or.inl e)
  have hit : G.IsCliqueTransversal Iᶜ := by
    apply free_of_avoidance
    · intro x hx y hy z hz xy xz yz
      have dx := degree_two sub yz.ne xy (bInd hx hy xy.ne) xz (bInd hx hz xz.ne)
      have dy := degree_two sub xz.ne xy.symm (bInd hy hx xy.ne.symm) yz (bInd hy hz yz.ne)
      have dz := degree_two sub xy.ne xz.symm (bInd hz hx xz.ne.symm) yz.symm (bInd hz hy yz.ne.symm)
      have c := cover x y z xy xz yz
      have := high x
      have := high y
      have := high z
      omega
    · intro x hx y hy e
      exact hi.isIndepSet hx hy e.1.ne (Or.inr e)
  exact Nat.sInf_le ⟨Iᶜ,hit,by rw [card_compl,Fintype.card_fin,hi.card_eq]⟩

/-- A maximum-degree-sized independent set of saturated base vertices provides
a single certificate for every supergraph, without searching for a partition. -/
theorem bound_of_saturated (B G : SimpleGraph V) (sub : B ≤ G) (v : V)
    (iso : ∀ x, ¬ B.Adj v x) (S : Finset V) (hv : v ∉ S)
    (ind : B.IsIndepSet (S : Set V)) (full : ∀ x ∈ S, S.card ≤ B.degree x) :
    G.cliqueTransversalNumber ≤ n - (S.card + 1) := by
  apply bound_of_test B G sub v iso S.card
  intro A _ _ small
  exact ⟨S,hv,rfl,ind,disjoint_left.mpr (fun x hx ha => (small x ha).not_ge (full x hx)),
    fun x hx _ _ _ h => by have := full x hx; omega,
    fun x hx _ _ _ h => False.elim (h.not_ge (full x hx))⟩

end Erdos151.Containment


/- The 92-vertex Google Research R(3,17) lower-bound witness, with an extra
isolated vertex labelled 92. The graph predicates below are evaluated by the
Lean kernel. Each row is an adjacency mask with the least-significant bit
corresponding to vertex 0. -/
namespace Erdos151.Example93
open SimpleGraph Finset

def rows : Array Nat := #[
  629850661579213140068927744, 1259701322005504775531008520, 43522567746127177669682192, 87045135492184020954925090,
  2649970201981316670800564292, 348180523531562159318310920, 696361083937472167639400720, 1392722167876069685429895680,
  309564257179128120759354433, 619128514358254042495453314, 1238257028716512483037417732, 633978862264416276587017,
  1265597694208902337414162, 2535915521080074772187172, 5062386165149590922268744, 10143661796090472692850832,
  2495827410223181737716892064, 40574647184922641701569088, 2557029375245322942508172416, 2637876435855547459310848256,
  324597177479381133612552704, 649194354958762267225105408, 1298388709917524534450210816, 120897341264288519102173185,
  87052325119799499480440834, 2940136075247046298567852036, 967178730114308152817385480, 696418748460291060167933968,
  1392834841886472061471293473, 309789602896340563930644547, 911422216580661837824134, 1239158420808734292577353996,
  2436763046708034282717721, 4873489199927923293815858, 9747052186832141425838176, 2495374035370472242973511880,
  58331021861162357754962304, 77976417494657131406705440, 2634249437033871432642233920, 311905669978628525626854400,
  623811339957257051253643520, 1866592699557204239956848640, 58032018020004310226068481, 38730562516535310432651266,
  2708008150650777790702456836, 154922250066141241730596876, 309844500132282483461210128, 619689000264002291846873136,
  1239378000529129933844840512, 458070848129322053664929, 5751844974998635782603138, 11503689949997271565730308,
  23007379899994543131460616, 7329133572320952672323632, 92029519599978172525842464, 1267256573574664085588418624,
  3443625363211298934253183104, 736236156799825380206739712, 79789916905492946790449664, 2944944627199301520692741121,
  938129097257081942057424896, 1876258194514163883578232836, 1276636310457567218431434761, 77392542344373887064621075,
  154785084688747774129307654, 309570169377495539668549708, 619140338754991096516968600, 1257320669161332310894969120,
  681276449203836269625953, 2477242483895215632661087426, 2725105796815070334814596, 5450211593630690157003528,
  10900423187261380314015248, 21800846374522760661568544, 43601692749041123209549888, 2563083464068851592310304896,
  2649984618112021385342771456, 348813541992364170048487936, 3328173962028482921330934784, 1395254167969456680193951744,
  314628257368152810589655041, 629256514735742946103795714, 1258513029472611242358620164, 41145980374461934918991881,
  82292108250818934162391058, 164583921488844938467737636, 329167842995695479351935048, 39667897479362897546576016,
  1316671371982781917407740192, 2720160556190542642283073, 2790805409108165540565746818, 1238356198480219410183028752,
  0]

def base : SimpleGraph (Fin 93) where
  Adj x y := x ≠ y ∧ (rows[x.val]!).testBit y.val = true ∧ (rows[y.val]!).testBit x.val = true
  symm := ⟨fun _ _ e => ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ e => e.1 rfl⟩

instance : DecidableRel base.Adj := fun x y => inferInstanceAs (Decidable
  (x ≠ y ∧ (rows[x.val]!).testBit y.val = true ∧ (rows[y.val]!).testBit x.val = true))

def witnesses : Finset (Fin 93) := {4,17,21,26,35,36,38,39,42,48,51,52,57,69,73,82}

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

theorem order93 (G : SimpleGraph (Fin 93)) (sub : base ≤ G) :
    G.cliqueTransversalNumber ≤ 76 := by
  have iso : ∀ x, ¬ base.Adj 92 x := by decide
  have outside : (92 : Fin 93) ∉ witnesses := by decide
  have ind : ∀ x ∈ witnesses, ∀ y ∈ witnesses, ¬ base.Adj x y := by decide
  have full : ∀ x ∈ witnesses, 16 ≤ (univ.filter (base.Adj x)).card := by decide
  have count : witnesses.card = 16 := by decide
  have sat : ∀ x ∈ witnesses, witnesses.card ≤ base.degree x := by
    intro x hx
    rw [count, ← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    exact full x hx
  have result := Erdos151.Containment.bound_of_saturated base G sub 92 iso witnesses outside
    (fun _ hx _ hy _ => ind _ hx _ hy) (fun x hx => by
      convert sat x hx using 2)
  simpa [count] using result

end Erdos151.Example93
