import FormalConjectures.ErdosProblems.«151»

/-! Independent choices of neighborhoods in vertex blocks. The expected
number of crossing edges bounds the loss needed to obtain a free set. -/
namespace Erdos151.BlockPacking
open Finset SimpleGraph
open scoped Classical BigOperators

variable {n : ℕ} {C Ω : Type*}
local notation "V" => Fin n

/-- A clique that cannot cross between cells must be contained in one cell. -/
private theorem free_in_cells (G : SimpleGraph V) (block : V → C) (I S : Finset V)
    (sub : I ⊆ S) (same : ∀ {x y}, x ∈ I → y ∈ I → G.Adj x y → block x = block y)
    (cells : ∀ i, G.IsCliqueTransversal (S.filter (fun x => block x = i))ᶜ) :
    G.IsCliqueTransversal Iᶜ := by
  intro K hk
  by_contra! h
  have inside {x} (hx : x ∈ K) : x ∈ I := by simpa using h x hx
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < K.card by have := hk.2; omega)
  obtain ⟨w,hw,escape⟩ := cells (block a) K hk
  apply (mem_compl.mp escape)
  refine mem_filter.mpr ⟨sub (inside hw),?_⟩
  by_cases eq : w = a
  · exact congrArg block eq
  · exact same (inside hw) (inside ha) (hk.1.1 hw ha eq)

/-- A trial picks a free set in each block. Delete one endpoint of every
selected crossing edge. What survives is free in the host. -/
theorem bound_of_trial (G : SimpleGraph V) (block : V → C)
    (S : Finset V) (edges : Finset (V × V)) (k : ℕ)
    (cells : ∀ i, G.IsCliqueTransversal (S.filter (fun x => block x = i))ᶜ)
    (lists : ∀ x ∈ S, ∀ y ∈ S, block x ≠ block y → G.Adj x y →
      (x,y) ∈ edges ∨ (y,x) ∈ edges)
    (budget : k + (edges.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)).card ≤ S.card) :
    G.cliqueTransversalNumber ≤ n-k := by
  let active := edges.filter (fun e => e.1 ∈ S ∧ e.2 ∈ S)
  let del := active.image Prod.fst
  let I := S \ del
  have inS {x} (hx : x ∈ I) : x ∈ S := (mem_sdiff.mp hx).1
  have notDel {x} (hx : x ∈ I) : x ∉ del := (mem_sdiff.mp hx).2
  have same {x y} (hx : x ∈ I) (hy : y ∈ I) (xy : G.Adj x y) : block x = block y := by
    by_contra neq
    rcases lists x (inS hx) y (inS hy) neq xy with e|e
    · exact notDel hx (mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨e,inS hx,inS hy⟩,rfl⟩)
    · exact notDel hy (mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨e,inS hy,inS hx⟩,rfl⟩)
  have hit := free_in_cells G block I S (fun _ => inS) same cells
  have dsub : del ⊆ S := by
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact (mem_filter.mp he).2.1
  have dc : del.card ≤ active.card := card_image_le
  have ic : k ≤ I.card := by
    change k ≤ (S \ del).card
    rw [card_sdiff_of_subset dsub]
    change k + active.card ≤ S.card at budget
    omega
  exact (Nat.sInf_le (show Iᶜ.card ∈ {j | ∃ T, G.IsCliqueTransversal T ∧ T.card = j}
    from ⟨Iᶜ,hit,rfl⟩)).trans (by rw [card_compl,Fintype.card_fin]; omega)

/-- An edge may occur in at most r trials. Double counting selected crossing
edges suffices, regardless of dependencies among different crossing edges. -/
theorem bound_of_trials [Fintype Ω] [Nonempty Ω] (G : SimpleGraph V) (block : V → C)
    (S : Ω → Finset V) (edges : Finset (V × V)) (k s t r : ℕ)
    (size : ∀ o, s ≤ (S o).card)
    (cells : ∀ o i, G.IsCliqueTransversal ((S o).filter (fun x => block x = i))ᶜ)
    (lists : ∀ o x, x ∈ S o → ∀ y ∈ S o, block x ≠ block y → G.Adj x y →
      (x,y) ∈ edges ∨ (y,x) ∈ edges)
    (frequency : ∀ e ∈ edges, (univ.filter (fun o => e.1 ∈ S o ∧ e.2 ∈ S o)).card ≤ r)
    (mean : edges.card * r < Fintype.card Ω * (t+1)) (budget : k+t ≤ s) :
    G.cliqueTransversalNumber ≤ n-k := by
  let active (o : Ω) := edges.filter fun e => e.1 ∈ S o ∧ e.2 ∈ S o
  have double : (∑ o, (active o).card) =
      ∑ e ∈ edges, (univ.filter (fun o => e.1 ∈ S o ∧ e.2 ∈ S o)).card := by
    simp only [active,card_filter]
    rw [sum_comm]
  have cap : (∑ o, (active o).card) ≤ edges.card * r := by
    rw [double]
    exact (sum_le_sum frequency).trans (by simp)
  have existsGood : ∃ o, (active o).card ≤ t := by
    by_contra! no
    have under := Finset.sum_le_sum (s := (univ : Finset Ω))
      (f := fun _ => t+1) (g := fun o => (active o).card) (fun o _ => no o)
    simp at under
    omega
  obtain ⟨o,good⟩ := existsGood
  apply bound_of_trial G block (S o) edges k (cells o) (lists o)
  change k + (active o).card ≤ (S o).card
  have := size o
  omega

/-- Directed edge count in the subgraph induced on S. -/
noncomputable def mass (J : SimpleGraph V) (S : Finset V) :=
  ∑ x ∈ S, (S.filter (J.Adj x)).card

/-- A discrete Turán bound valid for every simple graph, including the
integer-degree improvement on the interval from two to three. -/
theorem independent_of_mass (J : SimpleGraph V) (S : Finset V) :
    ∃ A ⊆ S, J.IsIndepSet (A : Set V) ∧ 6*S.card ≤ 12*A.card + mass J S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases non : S.Nonempty
    · let deg := fun x => (S.filter (J.Adj x)).card
      obtain ⟨v,hv,hmin⟩ := exists_min_image S deg non
      let K := insert v (S.filter (J.Adj v))
      let T := S \ K
      have hK : K ⊆ S := insert_subset hv (filter_subset _ _)
      have vk : v ∈ K := mem_insert_self _ _
      have tv : v ∉ T := fun h => (mem_sdiff.mp h).2 vk
      have ts : T ⊆ S := sdiff_subset
      have lt : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨ts,fun e => tv (e ▸ hv)⟩
      obtain ⟨A,at',ai,estimate⟩ := ih T lt
      have va : v ∉ A := fun h => tv (at' h)
      refine ⟨insert v A,insert_subset hv (at'.trans ts),?_,?_⟩
      · rw [coe_insert]
        apply ai.insert
        intro x hx _
        have h : ¬ J.Adj v x := fun vx => (mem_sdiff.mp (at' hx)).2
          (mem_insert_of_mem (mem_filter.mpr ⟨ts (at' hx),vx⟩))
        exact ⟨h,fun e => h e.symm⟩
      · have sizeK : K.card = deg v + 1 := by simp [K,deg]
        have sizes : T.card + K.card = S.card := card_sdiff_add_card_eq_card hK
        have lower : K.card * deg v ≤ ∑ x ∈ K, deg x := by
          calc
            _ = ∑ _ ∈ K, deg v := by simp
            _ ≤ _ := sum_le_sum (fun x hx => hmin x (hK hx))
        have rest : mass J T ≤ ∑ x ∈ T, deg x := by
          apply sum_le_sum
          intro x _
          exact card_le_card (filter_subset_filter _ ts)
        have split : (∑ x ∈ T, deg x) + (∑ x ∈ K, deg x) = mass J S :=
          sum_sdiff hK
        have pay : 6*(deg v + 1) ≤ 12+(deg v + 1)*deg v := by
          by_cases three : 3 ≤ deg v
          · obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le three
            rw [hd]
            nlinarith [Nat.zero_le (d*d)]
          · have small : deg v = 0 ∨ deg v = 1 ∨ deg v = 2 := by omega
            rcases small with e|e|e <;> rw [e] <;> decide
        rw [← sizeK] at pay
        rw [card_insert_of_notMem va]
        omega
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact ⟨∅,Subset.rfl,by simp,by simp [mass]⟩

/-- Apply the independence bound only to crossing edges. Internal edges are
allowed since each candidate cell is already free in the ambient graph. -/
theorem bound_of_cross_mass (G : SimpleGraph V) (block : V → C) (S : Finset V)
    (J : SimpleGraph V) (k : ℕ)
    (cells : ∀ i, G.IsCliqueTransversal (S.filter (fun x => block x = i))ᶜ)
    (cross : ∀ x ∈ S, ∀ y ∈ S, block x ≠ block y → G.Adj x y → J.Adj x y)
    (budget : mass J S + 12*k ≤ 6*S.card) : G.cliqueTransversalNumber ≤ n-k := by
  obtain ⟨A,sub,ai,size⟩ := independent_of_mass J S
  have hit := free_in_cells G block A S sub (by
    intro x y hx hy xy
    by_contra neq
    exact ai hx hy xy.ne (cross x (sub hx) y (sub hy) neq xy)) cells
  exact (Nat.sInf_le (show Aᶜ.card ∈ {j | ∃ T, G.IsCliqueTransversal T ∧ T.card = j}
    from ⟨Aᶜ,hit,rfl⟩)).trans (by rw [card_compl,Fintype.card_fin]; omega)


private noncomputable def incidences (J : SimpleGraph V) (A B : Finset V) :=
  ∑ x ∈ A, (B.filter (J.Adj x)).card

private theorem inc_comm (J : SimpleGraph V) (A B : Finset V) :
    incidences J A B = incidences J B A := by
  simp only [incidences,card_filter]
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [adj_comm]

private theorem inc_partition (J : SimpleGraph V) (A : Finset V) {K S : Finset V} (ks : K ⊆ S) :
    incidences J A (S \ K) + incidences J A K = incidences J A S := by
  unfold incidences
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : (S \ K).filter (J.Adj x) = S.filter (J.Adj x) \ K.filter (J.Adj x) := by
    ext z
    simp only [mem_filter,mem_sdiff]
    tauto
  rw [eq,card_sdiff_add_card_eq_card (filter_subset_filter _ ks)]

private theorem mass_partition (J : SimpleGraph V) {K S : Finset V} (ks : K ⊆ S) :
    mass J (S \ K) + 2*incidences J K S = mass J S + mass J K := by
  have a := inc_partition J S ks
  have b := inc_partition J (S \ K) ks
  have c := inc_partition J K ks
  rw [inc_comm J S (S \ K),inc_comm J S K] at a
  rw [inc_comm J (S \ K) K] at b
  change incidences J _ _ + 2*_ = incidences J S S + incidences J K K
  omega

private theorem mass_le_twice_products (J : SimpleGraph V) (N : Finset V)
    (ht : ∀ x ∈ N, ∀ y ∈ N, ∀ z ∈ N, J.Adj x y → J.Adj x z → ¬ J.Adj y z) :
    2 * mass J N ≤ N.card * N.card := by
  by_cases non : N.Nonempty
  · let f := fun x => (N.filter (J.Adj x)).card
    obtain ⟨w,hw,top⟩ := exists_max_image N f non
    let U := N.filter (J.Adj w)
    have us : U ⊆ N := filter_subset _ _
    have sizes := card_sdiff_add_card_eq_card us
    have one : (∑ x ∈ U, f x) ≤ U.card * (N \ U).card := by
      calc
        _ ≤ ∑ _ ∈ U, (N \ U).card := by
          apply sum_le_sum
          intro x hx
          apply card_le_card
          intro y hy
          obtain ⟨yn,xy⟩ := mem_filter.mp hy
          refine mem_sdiff.mpr ⟨yn,fun h => ?_⟩
          exact ht w hw x (us hx) y yn (mem_filter.mp hx).2 (mem_filter.mp h).2 xy
        _ = _ := by simp
    have two : (∑ x ∈ N \ U, f x) ≤ (N \ U).card * U.card := by
      calc
        _ ≤ ∑ _ ∈ N \ U, f w := sum_le_sum (fun x hx => top x (mem_sdiff.mp hx).1)
        _ = _ := by simp [U,f]
    have split : (∑ x ∈ N \ U, f x) + (∑ x ∈ U, f x) = mass J N := sum_sdiff us
    nlinarith [sq_nonneg ((U.card : ℤ) - (N \ U).card)]
  · rw [not_nonempty_iff_eq_empty.mp non]
    simp [mass]

private theorem closed_mass (J : SimpleGraph V) {S : Finset V} {v : V} :
    mass J (insert v (S.filter (J.Adj v))) = 2*(S.filter (J.Adj v)).card + mass J (S.filter (J.Adj v)) := by
  let N := S.filter (J.Adj v)
  have vn : v ∉ N := by simp [N]
  have atV : (N.filter (J.Adj v)) = N := by ext; simp [N]
  change (∑ x ∈ insert v N, ((insert v N).filter (J.Adj x)).card) = 2*N.card + mass J N
  rw [sum_insert vn,filter_insert]
  rw [if_neg (J.loopless.irrefl v),atV]
  have e : (∑ x ∈ N, ((insert v N).filter (J.Adj x)).card) =
      ∑ x ∈ N, ((N.filter (J.Adj x)).card + 1) := by
    apply sum_congr rfl
    intro x hx
    have xv : J.Adj x v := (mem_filter.mp hx).2.symm
    simp [filter_insert,xv,vn]
  rw [e,sum_add_distrib]
  simp [mass]
  omega

private theorem no_link_triangle (J : SimpleGraph V) (h4 : J.CliqueFree 4)
    {v x y z : V} (vx : J.Adj v x) (vy : J.Adj v y) (vz : J.Adj v z)
    (xy : J.Adj x y) (xz : J.Adj x z) : ¬ J.Adj y z := by
  intro yz
  have h3 : J.IsNClique 3 {x,y,z} := is3Clique_triple_iff.mpr ⟨xy,xz,yz⟩
  apply h4 _ (h3.insert (a := v) ?_)
  intro w hw
  simp only [mem_insert,mem_singleton] at hw
  rcases hw with rfl|rfl|rfl <;> assumption

private theorem mass_even (J : SimpleGraph V) (S : Finset V) : Even (mass J S) := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert v S hv ih =>
    have sub : {v} ⊆ insert v S := by simp
    have h := mass_partition J sub
    have eq : insert v S \ {v} = S := by ext; simp; grind
    rw [eq] at h
    obtain ⟨r,hr⟩ := ih
    refine ⟨r + incidences J {v} (insert v S),?_⟩
    have z : mass J {v} = 0 := by simp [mass]
    omega

private theorem closed_pair_bound (J : SimpleGraph V) (S : Finset V) (x y v w : V)
    (xv : J.Adj x v) (yv : J.Adj y v) (xw : J.Adj x w) (yw : J.Adj y w)
    (vs : v ∈ S) (ws : w ∈ S) (vw : v ≠ w) :
    let X := insert x (S.filter (J.Adj x))
    let Y := insert y (S.filter (J.Adj y))
    (X ∪ Y).card ≤ (S.filter (J.Adj x)).card + (S.filter (J.Adj y)).card := by
  intro X Y
  have sub : {v,w} ⊆ X ∩ Y := by
    intro a ha
    rcases mem_insert.mp ha with eq|eq
    · subst a
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨vs,xv⟩),
        mem_insert_of_mem (mem_filter.mpr ⟨vs,yv⟩)⟩
    · obtain rfl := mem_singleton.mp eq
      exact mem_inter.mpr ⟨mem_insert_of_mem (mem_filter.mpr ⟨ws,xw⟩),
        mem_insert_of_mem (mem_filter.mpr ⟨ws,yw⟩)⟩
  have h := card_le_card sub
  have eq := card_union_add_card_inter X Y
  have cx : X.card = (S.filter (J.Adj x)).card+1 := by simp [X]
  have cy : Y.card = (S.filter (J.Adj y)).card+1 := by simp [Y]
  simp [vw] at h
  omega

private theorem mass_removed (J : SimpleGraph V) {K S : Finset V} (sub : K ⊆ S)
    {d : ℕ} (low : ∀ x ∈ K, d ≤ (S.filter (J.Adj x)).card) :
    mass J (S \ K) + K.card*d ≤ mass J S := by
  have a : K.card*d ≤ incidences J K S := by
    calc
      _ = ∑ _ ∈ K, d := by simp
      _ ≤ _ := sum_le_sum low
  have b : mass J (S \ K) ≤ incidences J (S \ K) S := by
    apply sum_le_sum
    exact fun x _ => card_le_card (filter_subset_filter _ sdiff_subset)
  have c : incidences J (S \ K) S + incidences J K S = mass J S := sum_sdiff sub
  exact (Nat.add_le_add b a).trans c.le

private theorem unpaid (d rest total ds l : ℕ)
    (bad : ¬ rest + 10*(d+1) ≤ 24 + total)
    (part : rest + 2*ds = total + (2*d + l)) (cap : 2*l ≤ d*d)
    (low : (d+1)*d ≤ ds) (even : Even l) :
    (d = 3 ∨ d = 4) ∧ ds = (d+1)*d ∧ d < l := by
  have small : d < 5 := by
    by_contra! high
    obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le high
    nlinarith [Nat.zero_le (t*t)]
  obtain ⟨r,hr⟩ := even
  interval_cases d <;> omega

/-- The sharp affine sparse-graph inequality e(J) + 12 α(J) ≥ 5 |V(J)|
for four-clique-free J. The edge count in mass is directed. -/
theorem independent_of_mass_four (J : SimpleGraph V) (h4 : J.CliqueFree 4) (S : Finset V) :
    ∃ A ⊆ S, J.IsIndepSet (A : Set V) ∧ 10*S.card ≤ 24*A.card + mass J S := by
  induction S using Finset.strongInduction with
  | H S ih =>
    by_cases non : S.Nonempty
    · let deg := fun x => (S.filter (J.Adj x)).card
      obtain ⟨v,hv,hmin⟩ := exists_min_image S deg non
      let N := S.filter (J.Adj v)
      let d := N.card
      let K := insert v N
      have ns : N ⊆ S := filter_subset _ _
      have ks : K ⊆ S := insert_subset hv ns
      have kn : K.Nonempty := ⟨v,mem_insert_self _ _⟩
      have count : K.card = d+1 := by simp [K,N,d]
      have degrees (x : V) (hx : x ∈ S) : d ≤ deg x := hmin x hx
      -- This inductive extension is used for both the one- and the two-vertex move.
      have extend (A C : Finset V) (cn : C.Nonempty) (ac : A ⊆ C) (cs : C ⊆ S)
          (ai : J.IsIndepSet (A : Set V)) (cover : ∀ x ∈ A, ∀ y ∈ S, J.Adj x y → y ∈ C)
          (pay : mass J (S \ C) + 10*C.card ≤ 24*A.card + mass J S) :
          ∃ U ⊆ S, J.IsIndepSet (U : Set V) ∧ 10*S.card ≤ 24*U.card + mass J S := by
        obtain ⟨z,hz⟩ := cn
        have lt : S \ C ⊂ S := by
          refine Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,?_⟩
          intro eq
          have h : z ∈ S \ C := by rw [eq]; exact cs hz
          exact (mem_sdiff.mp h).2 hz
        obtain ⟨I,is,ii,size⟩ := ih _ lt
        have dis : Disjoint A I := disjoint_left.mpr (fun x ha hi => (mem_sdiff.mp (is hi)).2 (ac ha))
        have avoid {x y} (hx : x ∈ A) (hy : y ∈ I) (xy : J.Adj x y) : False :=
          (mem_sdiff.mp (is hy)).2 (cover x hx y (mem_sdiff.mp (is hy)).1 xy)
        refine ⟨A ∪ I,union_subset (ac.trans cs) (is.trans sdiff_subset),?_,?_⟩
        · intro x hx y hy ne xy
          rcases mem_union.mp hx with h|h <;> rcases mem_union.mp hy with f|f
          · exact ai h f ne xy
          · exact avoid h f xy
          · exact avoid f h xy.symm
          · exact ii h f ne xy
        · rw [card_union_of_disjoint dis]
          have := card_sdiff_add_card_eq_card cs
          omega
      by_cases pay : mass J (S \ K) + 10*K.card ≤ 24 + mass J S
      · apply extend {v} K kn (by simp [K]) ks (by simp) _ (by simpa using pay)
        intro x hx y hy xy
        obtain rfl := mem_singleton.mp hx
        exact mem_insert_of_mem (mem_filter.mpr ⟨hy,xy⟩)
      have part := mass_partition J ks
      have mk : mass J K = 2*d + mass J N := closed_mass J
      have cap := mass_le_twice_products J N (fun _ hx _ hy _ hz =>
        no_link_triangle J h4 (mem_filter.mp hx).2 (mem_filter.mp hy).2 (mem_filter.mp hz).2)
      change 2*mass J N ≤ d*d at cap
      have minimum : K.card*d ≤ incidences J K S := by
        calc
          _ = ∑ _ ∈ K, d := by simp
          _ ≤ _ := sum_le_sum (fun x hx => degrees x (ks hx))
      rw [count] at minimum pay
      rw [mk] at part
      obtain ⟨cases,tight,thick⟩ := unpaid d _ _ _ _ pay part cap minimum (mass_even J N)
      have regular (x : V) (hx : x ∈ K) : deg x = d := by
        have eq : (∑ _ ∈ K, d) = (∑ y ∈ K, deg y) := by
          simpa [incidences,deg,count] using tight.symm
        exact ((sum_eq_sum_iff_of_le (fun y hy => degrees y (ks hy))).mp eq x hx).symm
      have wedge : ∃ w ∈ N, 1 < (N.filter (J.Adj w)).card := by
        by_contra! h
        have t := sum_le_sum h
        simp only [sum_const,nsmul_eq_mul,mul_one] at t
        change mass J N ≤ d at t
        omega
      obtain ⟨w,wn,ww⟩ := wedge
      obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp ww
      obtain ⟨xn,wx⟩ := mem_filter.mp hx
      obtain ⟨yn,wy⟩ := mem_filter.mp hy
      have vx := (mem_filter.mp xn).2
      have vy := (mem_filter.mp yn).2
      have vw := (mem_filter.mp wn).2
      have noxy := no_link_triangle J h4 vw vx vy wx wy
      let X := insert x (S.filter (J.Adj x))
      let Y := insert y (S.filter (J.Adj y))
      let C := X ∪ Y
      have xs : X ⊆ S := insert_subset (ns xn) (filter_subset _ _)
      have ys : Y ⊆ S := insert_subset (ns yn) (filter_subset _ _)
      have cs : C ⊆ S := union_subset xs ys
      have bound : C.card ≤ deg x + deg y := closed_pair_bound J S x y v w vx.symm vy.symm
        wx.symm wy.symm hv (ns wn) vw.ne
      rw [regular x (mem_insert_of_mem xn), regular y (mem_insert_of_mem yn)] at bound
      have removed := mass_removed J cs (fun z hz => degrees z (cs hz))
      have xC : x ∈ C := mem_union_left _ (mem_insert_self _ _)
      have yC : y ∈ C := mem_union_right _ (mem_insert_self _ _)
      apply extend {x,y} C ⟨x,xC⟩ (insert_subset xC (singleton_subset_iff.mpr yC)) cs ?_ ?_ ?_
      · intro a ha b hb ab adj
        simp only [coe_insert,coe_singleton,Set.mem_insert_iff,Set.mem_singleton_iff] at ha hb
        rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;> first | exact ab rfl | exact noxy adj | exact noxy adj.symm
      · intro z hz a ha za
        rcases mem_insert.mp hz with h|h
        · subst z; exact mem_union_left _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,za⟩))
        · obtain rfl := mem_singleton.mp h
          exact mem_union_right _ (mem_insert_of_mem (mem_filter.mpr ⟨ha,za⟩))
      · simp only [card_pair ne]
        rcases cases with eq|eq <;> rw [eq] at bound removed <;> omega
    · rw [not_nonempty_iff_eq_empty.mp non]
      exact ⟨∅,Subset.rfl,by simp,by simp [mass]⟩

/-- The sharper conflict-graph bound when the crossing graph is K4-free. -/
theorem bound_of_cross_mass_four (G : SimpleGraph V) (block : V → C) (S : Finset V)
    (J : SimpleGraph V) (h4 : J.CliqueFree 4) (k : ℕ)
    (cells : ∀ i, G.IsCliqueTransversal (S.filter (fun x => block x = i))ᶜ)
    (cross : ∀ x ∈ S, ∀ y ∈ S, block x ≠ block y → G.Adj x y → J.Adj x y)
    (budget : mass J S + 24*k ≤ 10*S.card) : G.cliqueTransversalNumber ≤ n-k := by
  obtain ⟨A,sub,ai,size⟩ := independent_of_mass_four J h4 S
  have hit := free_in_cells G block A S sub (by
    intro x y hx hy xy
    by_contra neq
    exact ai hx hy xy.ne (cross x (sub hx) y (sub hy) neq xy)) cells
  exact (Nat.sInf_le (show Aᶜ.card ∈ {j | ∃ T, G.IsCliqueTransversal T ∧ T.card = j}
    from ⟨Aᶜ,hit,rfl⟩)).trans (by rw [card_compl,Fintype.card_fin]; omega)

/-- Sum the sharp conflict bound over a finite family of trials. A trial
may select a different number of vertices or a different conflict graph. -/
theorem sum_of_conflicts_four [Fintype Ω] (G : SimpleGraph V) (J : Ω → SimpleGraph V)
    (S : Ω → Finset V) (h4 : ∀ o, (J o).CliqueFree 4)
    (transfer : ∀ o A, A ⊆ S o → (J o).IsIndepSet (A : Set V) → G.IsCliqueTransversal Aᶜ) :
    (∑ o, 10*(S o).card) ≤ 24*Fintype.card Ω*(n-G.cliqueTransversalNumber) +
      ∑ o, mass (J o) (S o) := by
  have trial (o : Ω) : 10*(S o).card ≤ 24*(n-G.cliqueTransversalNumber) + mass (J o) (S o) := by
    obtain ⟨A,sub,ai,size⟩ := independent_of_mass_four (J o) (h4 o) (S o)
    have hit := transfer o A sub ai
    have bound := Nat.sInf_le (show Aᶜ.card ∈ {j | ∃ T, G.IsCliqueTransversal T ∧ T.card = j}
      from ⟨Aᶜ,hit,rfl⟩)
    change G.cliqueTransversalNumber ≤ Aᶜ.card at bound
    rw [card_compl,Fintype.card_fin] at bound
    have within := card_le_univ A
    rw [Fintype.card_fin] at within
    omega
  have combined := sum_le_sum (s := (univ : Finset Ω)) (fun o _ => trial o)
  simpa [sum_add_distrib,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using combined

end Erdos151.BlockPacking
