// Replay with clang++ or g++: c++ -O3 -std=c++17 check_erdos151.cpp -o check && ./check
// Embedded labelled triangle-free graphs in the standard graph6 format.
// The seed and sample sizes only choose a sufficient family of positive witnesses.
// Every negative hitting-set result follows from an exhaustive branching argument.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <random>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using Mask = unsigned __int128;
Mask bit(int vertex) { return Mask{1} << vertex; }
int size(Mask set) {
    return __builtin_popcountll(static_cast<uint64_t>(set))
         + __builtin_popcountll(static_cast<uint64_t>(set >> 64));
}
int first(Mask nonempty) {
    const auto low = static_cast<uint64_t>(nonempty);
    return low ? __builtin_ctzll(low) : 64 + __builtin_ctzll(static_cast<uint64_t>(nonempty >> 64));
}
void require(bool condition, const std::string& message) {
    if (!condition) throw std::runtime_error(message);
}

struct Seed { int order, alpha; std::string graph6; std::vector<std::vector<int>> witnesses; };
const Seed seeds[] = {
    {39, 9, R"g6(fhcKIC`DK@GBH@C_`HK@GOCcc@Gc@GQOc_P@D?KGCOOoG_`OG_hA`@?oGOSI@AA`GCKACSGGDHC@OG_aOGCSGcA_D_C_SOIGA_PC_???AaAaADABGCOAgH@COT?O_)g6", {
        {0, 8, 12, 18, 20, 22, 29, 30, 36},
        {1, 8, 18, 20, 22, 29, 30, 33, 36}}},
    {46, 10, R"g6(m`WQA_C`CsA?EK?CSoO`?PA?LCQ?A`D_A?AK?CC?G?bGAc??_S?WI??__?]GAQ_GATM?H???IdCEW?HDI?o?HCAXAGZ?e_?`AGwOA?Dg?m??`eQ?`?_OcQG?kI??Cp??D_CAPIsP?AeE??OK@DA@GHECQAoH?C?AOA`C@p?Q?`_OH?)g6", {
        {0, 4, 5, 7, 18, 19, 25, 31, 34, 42}}},
    {52, 11, R"g6(s???C@?GCg`?H?O_E??`??C?C?_DG?_c??`?OCgBAO?S?_?[?@?i?O_W_DGFS?`?KOAC?I_CCgyaCGD\?Q_@VO?`?Ay?Cg?ji??_PUS?P?@T[?`??biGO_?Iy_CG?@VOG`??@TQAK@GIyc?G@AYy_?GC_C\O?c@G?VCGH?`?A}`?GACGjAS?_?HOSOg@?C?@BSD_@A?CfgAO??_CGj?CG_CG@vC?`?)g6", {
        {1, 15, 17, 20, 25, 30, 31, 33, 34, 35, 39}}},
    {57, 12, R"g6(x??CAA_SDOY_Y_lOJSDY_Ti?jS?jS?Ti?DY_?jS?AlO?DY_?DY_?AlO??jS??DY_??Ti???jS???jS???Ti???DY_???jS???AlO???DY_???DY_???AlO????jS????DY_????Ti?????jSC????jSA????TiA_???DY_S????jSDO???AlOY_???DY_Y_???DY_lO???AlOJS????jSDY_???DY_Ti????Ti?jS????jS?jS????jS?Ti????Ti?DY_???DY_)g6", {
        {1, 3, 8, 20, 22, 24, 25, 27, 44, 46, 51, 53}}},
    {60, 12, R"g6({?@KIchdISchChAC_dGCh?Ac?dG?dG?Qe?ChO?dH?ASq?ChQ?ChGOASaO?dGO?Ch?O?QcAO?dG?O?dGH??Qc?Q?Ch?AO?dK?G?ASg?Q?ChG?Q?Chc?H?ASh?AO?dH??Q?ChC_@G?QcG?AO?dG??AO?dGC_@G?Qc?G?Q?Ch?O?A??dG?c?H?AS_@G?Q?Ch{?H?AO?cO?c?H?ASCGH?AO?dKh??A??ChQ?C_@G?QED?????QdHs?H?AO?_GQ?C_@G?Q_C_@G?Q?EgHOAO?c?HQC?H?AO?c?FiSh?AO?c?G)g6", {
        {10, 15, 18, 20, 25, 32, 37, 39, 42, 50, 57, 59}}},
    {63, 13, R"g6(~??~Cp`_oK`aECKCKAE?`cCKOOq_`a_``OOoSCKA_`_IAE?SCK?SCK_IAEGA_``?SCKC@OOoGA_`_GA_`_C@OOo@?SCK?GA_`_?_IAE?@?SCK?@?SCK??_IAEO?GA_`a?@?SCKG?C@OOoO?GA_`_O?GA_`_G?C@OOoA?@?SCK?O?GA_`c@??_IAEGA?@?SCKgA?@?SCKS@??_IAED?O?GA_`_gA?@?SCKA_G?C@OOoD?O?GA_`cD?O?GA_`aA_G?C@OOo_gA?@?SCKCD?O?GA_`_OS@??_IAEO_gA?@?SCKo_gA?@?SCKWOS@??_IAEECD?O?GA_`_)g6", {
        }},
    {72, 14, R"g6(~?@GCQa`OSA_I?S_SOICA__SA@OCAcCAeA@P__SKCA_oOI@__S@__S?oOI?KCA_@__S?EA@Q?KCAa?KCA`?EA@OO@__Sa?KCAaG?oOICO@__SCO@__SAG?oOI?a?KCAcCO@__SOP?EA@O_a?KCA__a?KCAcOP?EA@PCCO@__SG_a?KCA_aAG?oOI@CCO@__S@CCO@__S?aAG?oOI?G_a?KCA_@CCO@__S?COP?EA@Q?G_a?KCAe?G_a?KCAb?COP?EA@Oo@CCO@__SE?G_a?KCA_W?aAG?oOI?o@CCO@__S_o@CCO@__SOW?aAG?oOICE?G_a?KCA__o@CCO@__SAB?COP?EA@OCE?G_a?KCA_CE?G_a?KCAcAB?COP?EA@P?_o@CCO@__SgCE?G_a?KCAa_OW?aAG?oOID?_o@CCO@__S)g6", {
        {0, 7, 13, 14, 20, 21, 27, 34, 35, 41, 48, 55, 65, 71}}},
    {73, 14, R"g6(~?@HdSggS@_gA_C?DO?c?g_`IATC__?_IA?S_?DCC?GOAAo__DO__`_OB?aC@?`O_?DDA??SIC?_giCC?gDA??SDO_?`?I??_i?_?QAc@O__@C@O_?DAAgOOO__IC??kCDS__`GOS?IAD__ADC?__?I??_GOODAA?SCC@O_?D___iCC?IA?OgOAAoCC@O_?DO?CDO__d_A@A_OBAa@__AD?_`OCC@O_?DD?OODA??SI__?IC?_kI?_cICC?iD?OODAA?S`OCCDO__@CI???I??_gOaAA?g?PA_`OCC@O??d_`ScCDO??D?Oi?AAgOO?cCI?__ICC?G?`OCCDS__`WACAGOC?AAD?CA@_?aDC?cCCi__CI??_G?AD?OODAA?SC_`O?C@O__D??CI___iCC?G?O?gA?OgOAAs?_`OCC@O_?D?`A?CHA`C@I?)g6", {
        {2, 4, 10, 13, 18, 32, 34, 44, 46, 48, 54, 63, 66, 68},
        {0, 2, 4, 10, 13, 18, 34, 44, 46, 48, 55, 63, 68, 72},
        {1, 5, 7, 9, 16, 36, 43, 45, 47, 49, 51, 53, 60, 62},
        {0, 2, 10, 13, 18, 29, 34, 46, 48, 53, 55, 63, 68, 72}}},
    {78, 15, R"g6(~?@MCO_cPCG_aPCPCGaAG_PC@COAG_AG_@CQ?PCOAG`?GaA?PCa?PCp?GaKOAG`a?PCEG@COKOAG_KOAG_EG@CO@a?PC?KOAG_?p?Ga?@a?PC?@a?PC_?p?GaG?KOAGd?@a?PCS?EG@CQg?KOAGag?KOAG`S?EG@COT?@a?PCAg?KOAG_I_?p?Ga?T?@a?PC?T?@a?PC?I_?p?Ga?Ag?KOAG_?T?@a?PC?@S?EG@CQ?Ag?KOAGe?Ag?KOAGb?@S?EG@COo?T?@a?PCE?Ag?KOAGcW?I_?p?GaGo?T?@a?PCGo?T?@a?PCCW?I_?p?Ga@E?Ag?KOAG_Go?T?@a?PC?b?@S?EG@CO@E?Ag?KOAG_@E?Ag?KOAGc?b?@S?EG@CP?Go?T?@a?PCG@E?Ag?KOAG__CW?I_?p?GaP?Go?T?@a?PCP?Go?T?@a?PCG_CW?I_?p?GaAG@E?Ag?KOAGcP?Go?T?@a?PCPC?b?@S?EG@COaG@E?Ag?KOAG_)g6", {
        {0, 5, 10, 14, 18, 22, 26, 27, 31, 32, 36, 40, 45, 62, 74}}},
    {92, 16, R"g6(~?@[AGOOAAOP@QAQAH@AOOQA@WGAOOAO?@GG?QA?AOO?H@O?QAO?QAG?H@A?AOOO?Q?`?@GJA?AORA?AOP`?@GIWO?Q?RA?AOOKG?H@AWO?QA?WO?UA@KG?H@?RA?AO??Wo?QA?H`?@GG?BA?AOS?RA?AOQ?H`?@GG_AOO?QAK?BA?AOOO@KG?H@@_?WO?UA?_AWO?QA`O@KG?H?GK?BA?AOP?_AWO?QACA?H`?@GGKC?RA?AOOGC?RA?AOOCA?H`?@GG@@_?GO?QA?GC?RA?AOO?_O@KG?H?O@?_?WO?QA?@__AWO?QAG?_o?KG?H@Q?GC?RA?AOUO@?_AWO?QAW?EA?H`?@GGq?GC?BA?AOOq?GC?RA?AOOH?CE_?`?@WIEO@?_AWO?QAOq?GC?RA?AO@BG?_o?KG?H@AE?@?_AWO?QAAEO@?_AWO?QA@B??oO@KG?H@?Oq?GC?BA?AOOAE?@?_AWO?QA?GX?CA?@`?@GG?Oq?GC?RA?AOO?O_?KC?RA??O??GX?CA?H`?@GI?AEO@?_AWO?QAO?Oq?GK?BA?AOP?@BG?_O@KG?H@Q?AEO@?_AWO?QAQ?AE?@__AOOOQAH?@BG?_o?KG?H@AO?Oq?GC?RA?AOOQ?AAO@@_?GO?UA@G?GX?CA?H`?@GIAO?Oo?KC?rA?AOAAO?OQ?GCABA?AOOO?UA?H@?@G?_s?C)g6", {
        {4, 17, 21, 26, 35, 36, 38, 39, 42, 48, 51, 52, 57, 69, 73, 82}}},
};

std::vector<Mask> decode(const Seed& seed) {
    const auto& code = seed.graph6;
    size_t cursor = 0;
    auto read = [&]() {
        require(cursor < code.size(), "truncated graph6");
        int value = static_cast<unsigned char>(code[cursor++]) - 63;
        require(0 <= value && value <= 63, "invalid graph6 character");
        return value;
    };
    int n = read();
    if (n == 63) {
        n = 0;
        for (int j = 0; j < 3; ++j) n = (n << 6) | read();
    }
    require(n == seed.order && n < 127, "order mismatch");
    std::vector<Mask> adj(n);
    int block = 0, remaining = 0;
    for (int y = 0; y < n; ++y) for (int x = 0; x < y; ++x) {
        if (remaining == 0) { block = read(); remaining = 6; }
        if (block & (1 << --remaining)) {
            adj[x] |= bit(y);
            adj[y] |= bit(x);
        }
    }
    require(cursor == code.size() && (block & ((1 << remaining)-1)) == 0, "trailing graph6 data");
    return adj;
}

void check_triangle_free(const std::vector<Mask>& adj) {
    for (int x = 0; x < static_cast<int>(adj.size()); ++x) {
        for (Mask nbrs = adj[x]; nbrs; nbrs &= nbrs-1) {
            int y = first(nbrs);
            require(y != x && (adj[y] & bit(x)), "not a simple undirected graph");
            require(!(adj[y] & adj[x]), "triangle found");
        }
    }
}

struct Family {
    const std::vector<Mask>& adj;
    const size_t limit;
    std::vector<Mask> sets;
    uint64_t total = 0;
    std::mt19937_64 generator{151};

    // Vertices are selected in increasing order. The first s vertices of any
    // independent (s+1)-set expose an available extension at the leaf.
    void enumerate(Mask chosen, Mask available, int needed) {
        if (needed == 0) {
            require(!available, "independence number exceeds the stated value");
            ++total;
            if (sets.size() < limit) {
                sets.push_back(chosen);
            } else {
                auto slot = generator() % total;
                if (slot < limit) sets[slot] = chosen;
            }
            return;
        }
        while (size(available) >= needed) {
            int x = first(available);
            available &= available-1;
            enumerate(chosen | bit(x), available & ~adj[x], needed-1);
        }
    }
};

// Does some independent subset of the eligible vertices meet every row? At an
// unhit row a solution has to use one of its available vertices; try all choices.
bool can_hit(const std::vector<Mask>& adj, const std::vector<Mask>& rows, Mask chosen, Mask available) {
    Mask pivot = 0;
    int best = 128;
    for (Mask row : rows) {
        if (row & chosen) continue;
        Mask choices = row & available;
        if (!choices) return false;
        if (size(choices) < best) { best = size(choices); pivot = choices; }
    }
    if (!pivot) return true;
    while (pivot) {
        int x = first(pivot);
        pivot &= pivot-1;
        available &= ~bit(x);
        if (can_hit(adj, rows, chosen | bit(x), available & ~adj[x])) return true;
    }
    return false;
}

void check_containment(const std::vector<Mask>& adj, const Seed& seed) {
    std::vector<Mask> risky_pairs;
    Mask low = 0, eligible = 0;
    for (int y = 0; y < seed.order; ++y) {
        if (size(adj[y])+2 <= seed.alpha) low |= bit(y);
        if (size(adj[y]) >= seed.alpha) continue;
        eligible |= bit(y);
        for (int x = 0; x < y; ++x) {
            if ((eligible & bit(x)) && !(adj[x] & bit(y)) && !(adj[x] & adj[y]))
                risky_pairs.push_back(bit(x) | bit(y));
        }
    }
    std::vector<Mask> rows;
    for (const auto& vertices : seed.witnesses) {
        Mask row = 0;
        for (int x : vertices) {
            require(0 <= x && x < seed.order, "invalid witness vertex");
            require(!(row & (bit(x) | adj[x])), "row repeats a vertex or contains an edge");
            row |= bit(x);
        }
        require(size(row) == seed.alpha && size(row & low) <= 1, "invalid row size or degree");
        for (Mask pair : risky_pairs) require((row & pair) != pair, "row contains a risky pair");
        rows.push_back(row);
    }
    require(!can_hit(adj, rows, 0, eligible), "unresolved spanning base");
}

// Independent A and T satisfy the constraints in EdgeRepair.BaseTest. An
// independent s-set avoiding the spine can only be hit by A. A row containing
// the spine can be hit by A or T. Try every permitted completion of one row.
bool can_hit_book(const std::vector<Mask>& adj, const std::vector<Mask>& sets, int spine,
                  Mask chosen_a, Mask chosen_t, Mask allow_a, Mask allow_t) {
    Mask pivot_a = 0, pivot_t = 0;
    int best = 257;
    for (Mask row : sets) {
        if (row & chosen_a) continue;
        bool contains_spine = row & bit(spine);
        if (contains_spine && (row & chosen_t)) continue;
        Mask a = row & allow_a;
        Mask t = contains_spine ? row & allow_t : 0;
        if (!(a | t)) return false;
        int count = size(a) + size(t);
        if (count < best) { best = count; pivot_a = a; pivot_t = t; }
    }
    if (!(pivot_a | pivot_t)) return true;
    while (pivot_a) {
        int x = first(pivot_a);
        pivot_a &= pivot_a-1;
        allow_a &= ~bit(x);
        Mask blocked_t = (adj[spine] & bit(x)) ? adj[x] : 0;
        if (can_hit_book(adj, sets, spine, chosen_a | bit(x), chosen_t,
                         allow_a & ~adj[x], allow_t & ~(bit(x) | blocked_t))) return true;
    }
    while (pivot_t) {
        int x = first(pivot_t);
        pivot_t &= pivot_t-1;
        allow_t &= ~bit(x);
        if (can_hit_book(adj, sets, spine, chosen_a, chosen_t | bit(x),
                         allow_a & ~(bit(x) | (adj[x] & adj[spine])), allow_t & ~adj[x])) return true;
    }
    return false;
}

// In the exceptional family, this triangle-free extension witnesses sharpness
// at 13. Every changed old vertex gains exactly one edge. Labels start at 0.
void check_order64(std::vector<Mask> adj) {
    for (Mask row : adj) require(size(row) == 12, "63-base is not 12-regular");
    adj.push_back(0);
    auto add = [&](int x, int y) {
        require(!(adj[x] & bit(y)), "repeated extension edge");
        adj[x] |= bit(y); adj[y] |= bit(x);
    };
    for (int x : {3,4,5,24,25,26,45,46,47}) add(x,63);
    for (int offset = 0; offset < 3; ++offset) {
        for (auto pair : std::vector<std::pair<int,int>>{{0,27},{6,42},{9,36},{12,39},
                  {15,51},{18,54},{21,48},{30,57},{33,60}}) add(pair.first+offset,pair.second+offset);
    }
    check_triangle_free(adj);
    Family family{adj, 1, {}};
    family.enumerate(0, bit(64)-1, 13);
    require(family.total > 0, "no independent 13-set");
    std::cout << "     64-vertex triangle-free witness: alpha 13, maximum sets " << family.total << '\n';
}

int main() {
    try {
        for (const Seed& seed : seeds) {
            auto adj = decode(seed);
            check_triangle_free(adj);
            const Mask all = bit(seed.order)-1;
            const size_t book_size = seed.order == 63 ? 2048 : (seed.order == 72 ? 2000 : 500);
            Family book{adj, book_size, {}};
            book.enumerate(0, all, seed.alpha);
            require(book.total > 0, "stated independence number is too large");
            std::cout << "base " << seed.order << ", alpha " << seed.alpha
                      << ", maximum sets " << book.total << std::endl;
            if (seed.order == 63) {
                check_order64(adj);
            } else {
                check_containment(adj, seed);
                std::cout << "     spanning certificate: " << seed.witnesses.size()
                          << " explicit witness set(s) verified\n";
            }
            for (int spine = 0; spine < seed.order; ++spine) {
                require(!can_hit_book(adj, book.sets, spine, 0, 0, all & ~bit(spine),
                                      all & ~(bit(spine) | adj[spine])), "unresolved book spine");
            }
            std::cout << "     book certificate: all " << seed.order << " spines passed" << std::endl;
        }
    } catch (const std::exception& e) {
        std::cerr << "FAILED: " << e.what() << '\n'; return 1;
    }
}
