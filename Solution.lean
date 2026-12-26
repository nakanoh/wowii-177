/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.List.Sort
public import Mathlib

/-!
# Written on the Wall II - Conjecture 177 (Tree & Complete Graph Variants) — Solution

Kernel-verified Lean 4 + Mathlib (`v4.36.0`) proofs of two special cases of
[Written on the Wall II, Conjecture 177](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):
- `conjecture177.variants.isTree`: every finite tree on at least two vertices.
- `conjecture177.variants.completeGraph`: every finite complete graph on at least two vertices.
-/

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `Ls G` is the maximum number of leaves over all spanning trees of `G`.
It is defined to be `0` when `G` is not connected. -/
noncomputable def Ls (G : SimpleGraph α) [DecidableRel G.Adj] : ℝ :=
  open scoped Classical in
  letI spanningTrees := { T : Subgraph G | T.IsSpanning ∧ IsTree T.coe }
  letI leaves (T : Subgraph G) := T.verts.toFinset.filter (fun v => T.degree v = 1)
  letI num_leaves (T : Subgraph G) := (leaves T).card
  sSup (Set.image (fun T => (num_leaves T : ℝ)) spanningTrees)

/-- `largestInducedBipartiteSubgraphSize G` is the size of a largest induced
bipartite subgraph of `G`. -/
noncomputable def largestInducedBipartiteSubgraphSize (G : SimpleGraph α) : ℕ :=
  sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n }

/-- `b G` is the number of vertices of a largest induced bipartite subgraph of `G`.
Returned as a real number. -/
noncomputable def b (G : SimpleGraph α) : ℝ :=
  (largestInducedBipartiteSubgraphSize G : ℝ)

/-- The degree sequence of a graph, sorted in nondecreasing order. -/
noncomputable def degreeSequence (G : SimpleGraph α) [DecidableRel G.Adj] : List ℕ :=
  (Finset.univ.val.map fun v : α => G.degree v).sort (· ≤ ·)

/-- The **second-smallest degree** of `G`'s degree sequence — DeLaVina's `σ(G)`. -/
noncomputable def secondSmallestDegree (G : SimpleGraph α) [DecidableRel G.Adj] : ℕ :=
  (degreeSequence G).getD 1 0

end SimpleGraph

namespace WrittenOnTheWallII.GraphConjecture177

open SimpleGraph

section Helpers

variable {α : Type*} [Fintype α] [DecidableEq α]

omit [DecidableEq α] in
private lemma card_le_Ls_of_spanningTree (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : Subgraph G) (hspan : T.IsSpanning) (hT : IsTree T.coe) :
    open scoped Classical in
    ((T.verts.toFinset.filter (fun v => T.degree v = 1)).card : ℝ) ≤ Ls G := by
  classical
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card α : ℝ), ?_⟩
    rintro _ ⟨T', _, rfl⟩
    dsimp only
    exact_mod_cast (Finset.card_le_univ _)
  · exact ⟨T, ⟨hspan, hT⟩, rfl⟩

omit [DecidableEq α] in
private lemma card_le_Ls_of_leaf_set (G : SimpleGraph α) [DecidableRel G.Adj]
    (T : Subgraph G) (hspan : T.IsSpanning) (hT : IsTree T.coe)
    (S : Finset α) (hS : ∀ v ∈ S, (T.neighborSet v).ncard = 1) :
    (S.card : ℝ) ≤ Ls G := by
  classical
  have hle_Ls := card_le_Ls_of_spanningTree G T hspan hT
  have hsub : S ⊆ T.verts.toFinset.filter (fun v => T.degree v = 1) := by
    intro v hv
    refine Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr (hspan v), ?_⟩
    have hnc : (T.neighborSet v).ncard = 1 := hS v hv
    rw [Set.ncard_eq_toFinset_card'] at hnc
    unfold Subgraph.degree
    rw [← Set.toFinset_card]
    convert hnc
  exact (by exact_mod_cast Finset.card_le_card hsub : (S.card : ℝ) ≤ _).trans hle_Ls

omit [DecidableEq α] in
private lemma b_eq_card_of_isBipartite (G : SimpleGraph α) (hB : G.IsBipartite) :
    b G = (Fintype.card α : ℝ) := by
  unfold b largestInducedBipartiteSubgraphSize
  have heq : sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } =
      Fintype.card α := by
    apply le_antisymm
    · apply csSup_le
      · exact ⟨0, ∅, ⟨Coloring.mk (fun v => False.elim (Finset.notMem_empty _ v.property))
          (fun {u} => False.elim (Finset.notMem_empty _ u.property))⟩, rfl⟩
      · rintro n ⟨s, _, rfl⟩; exact s.card_le_univ
    · apply le_csSup
      · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
      · refine ⟨Finset.univ, ?_, Finset.card_univ⟩
        obtain ⟨c⟩ := hB
        exact ⟨Coloring.mk (fun v => c v.val) (fun {u v} huv => c.valid huv)⟩
  exact_mod_cast heq

private lemma two_le_b_of_nontrivial [Nontrivial α] (G : SimpleGraph α) :
    (2 : ℝ) ≤ b G := by
  unfold b largestInducedBipartiteSubgraphSize
  obtain ⟨u, v, huv⟩ := exists_pair_ne α
  have hbip : (G.induce ({u, v} : Finset α)).IsBipartite := by
    refine ⟨Coloring.mk (fun x => if x.val = u then 0 else 1) ?_⟩
    intro a b hab
    have hne : a.val ≠ b.val := G.ne_of_adj hab
    have ha := a.property; have hb := b.property
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
               Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hne (ha.trans hb.symm)).elim
    · simp [ha, hb, huv.symm]
    · simp [ha, hb, huv.symm]
    · exact (hne (ha.trans hb.symm)).elim
  have hle : 2 ≤ sSup { n | ∃ s : Finset α, (G.induce s).IsBipartite ∧ s.card = n } := by
    apply le_csSup
    · exact ⟨Fintype.card α, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
    · exact ⟨{u, v}, hbip, Finset.card_pair huv⟩
  exact_mod_cast hle

private lemma no_adj_leaves_of_card_ge_three
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hconn : T.Connected) (hcard : 3 ≤ Fintype.card α)
    {u v : α} (hu : T.degree u = 1) (hv : T.degree v = 1) (huv : T.Adj u v) :
    False := by
  have hnu : ∀ x, T.Adj u x → x = v := fun x hux => by
    have h1 : (T.neighborFinset u).card = 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hu
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hxw : x = w := by simpa [hw] using (T.mem_neighborFinset u x).mpr hux
    have hvw : v = w := by simpa [hw] using (T.mem_neighborFinset u v).mpr huv
    exact hxw.trans hvw.symm
  have hnv : ∀ x, T.Adj v x → x = u := fun x hvx => by
    have h1 : (T.neighborFinset v).card = 1 := by
      simpa [SimpleGraph.card_neighborFinset_eq_degree] using hv
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h1
    have hxw : x = w := by simpa [hw] using (T.mem_neighborFinset v x).mpr hvx
    have huw : u = w := by simpa [hw] using (T.mem_neighborFinset v u).mpr huv.symm
    exact hxw.trans huw.symm
  have hsub : ({u, v} : Finset α).card < (Finset.univ : Finset α).card := by
    have := Finset.card_pair huv.ne
    simp only [Finset.card_univ]; omega
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hsub
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨p⟩ := hconn u z
  have hstay : ∀ {a b : α}, T.Walk a b → (a = u ∨ a = v) → (b = u ∨ b = v) := by
    intro a b q ha
    induction q with
    | nil => exact ha
    | @cons a c b hac _ ih =>
      apply ih
      rcases ha with rfl | rfl
      · exact Or.inr (hnu c hac)
      · exact Or.inl (hnv c hac)
  rcases hstay p (Or.inl rfl) with rfl | rfl
  · exact hz.1 rfl
  · exact hz.2 rfl

private lemma exists_leaf_absorbing_indep
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree) (hcard : 3 ≤ Fintype.card α)
    (I : Finset α) (hI : T.IsIndepSet (I : Set α)) :
    let L := Finset.univ.filter fun v => T.degree v = 1
    ∃ I' : Finset α, T.IsIndepSet (I' : Set α) ∧ L ⊆ I' ∧ I.card ≤ I'.card := by
  intro L
  have aux : ∀ k (J : Finset α), (L \ J).card = k → T.IsIndepSet (J : Set α) →
      ∃ I' : Finset α, T.IsIndepSet (I' : Set α) ∧ L ⊆ I' ∧ J.card ≤ I'.card := by
    intro k
    induction k with
    | zero =>
      intro J hzero hJ
      exact ⟨J, hJ, Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hzero), le_rfl⟩
    | succ k ih =>
      intro J hcardJ hJ
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (L \ J).card)
      rw [Finset.mem_sdiff] at hu
      obtain ⟨huL, hunJ⟩ := hu
      have hdegu : T.degree u = 1 := (Finset.mem_filter.mp huL).2
      have hnu_card : (T.neighborFinset u).card = 1 := by
        simpa [SimpleGraph.card_neighborFinset_eq_degree] using hdegu
      obtain ⟨w, hnw⟩ := Finset.card_eq_one.mp hnu_card
      have huw : T.Adj u w := (T.mem_neighborFinset u w).mp (by simp [hnw])
      have huniq : ∀ x, T.Adj u x → x = w := fun x hux => by
        simpa [hnw] using (T.mem_neighborFinset u x).mpr hux
      have hnwL : w ∉ L := fun hwL =>
        no_adj_leaves_of_card_ge_three T hT.connected hcard hdegu (Finset.mem_filter.mp hwL).2 huw
      by_cases hwJ : w ∈ J
      · let J' := insert u (J.erase w)
        have hJ'_indep : T.IsIndepSet (J' : Set α) := by
          intro a ha b hb hne_ab hadj
          simp only [J', Finset.coe_insert, Finset.coe_erase, Set.mem_insert_iff,
                     Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | ⟨haJ, haw⟩ <;> rcases hb with rfl | ⟨hbJ, hbw⟩
          · exact hne_ab rfl
          · exact hbw (huniq b hadj)
          · exact haw (huniq a hadj.symm)
          · exact hJ haJ hbJ hne_ab hadj
        have hJ'_card : J'.card = J.card := by
          have hun_er : u ∉ J.erase w := fun h => hunJ (Finset.mem_of_mem_erase h)
          rw [Finset.card_insert_of_notMem hun_er, Finset.card_erase_of_mem hwJ]
          have : 0 < J.card := Finset.card_pos.mpr ⟨w, hwJ⟩
          omega
        have hsdiff : L \ J' = (L \ J).erase u := by
          ext x
          simp only [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or, not_and]
          constructor
          · rintro ⟨hxL, hxu, hxJ⟩
            refine ⟨hxu, hxL, fun hx => ?_⟩
            have hxw : x = w := by by_contra h; exact hxJ h hx
            exact hnwL (hxw ▸ hxL)
          · rintro ⟨hxu, hxL, hxJ⟩
            exact ⟨hxL, hxu, fun _ hx => hxJ hx⟩
        have hcardJ' : (L \ J').card = k := by
          rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨huL, hunJ⟩), hcardJ]
          omega
        obtain ⟨I', hI'_ind, hLI', hle⟩ := ih J' hcardJ' hJ'_indep
        exact ⟨I', hI'_ind, hLI', hJ'_card ▸ hle⟩
      · let J' := insert u J
        have hJ'_indep : T.IsIndepSet (J' : Set α) := by
          intro a ha b hb hne_ab hadj
          simp only [J', Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at ha hb
          rcases ha with rfl | haJ <;> rcases hb with rfl | hbJ
          · exact hne_ab rfl
          · exact hwJ (huniq b hadj ▸ hbJ)
          · exact hwJ (huniq a hadj.symm ▸ haJ)
          · exact hJ haJ hbJ hne_ab hadj
        have hsdiff : L \ J' = (L \ J).erase u := by
          ext x; simp [J', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]; tauto
        have hcardJ' : (L \ J').card = k := by
          rw [hsdiff, Finset.card_erase_of_mem (Finset.mem_sdiff.mpr ⟨huL, hunJ⟩), hcardJ]
          omega
        obtain ⟨I', hI'_ind, hLI', hle⟩ := ih J' hcardJ' hJ'_indep
        exact ⟨I', hI'_ind, hLI', (Finset.card_le_card (Finset.subset_insert u J)).trans hle⟩
  exact aux (L \ I).card I rfl hI

private lemma forest_neighbor_card_ge
    (T : SimpleGraph α) [DecidableRel T.Adj]
    (hT : T.IsTree) (S : Finset α) (hSne : S.Nonempty)
    (hSindep : ∀ u ∈ S, ∀ v ∈ S, ¬ T.Adj u v)
    (hSdeg : ∀ u ∈ S, 2 ≤ T.degree u) :
    let N := S.biUnion fun u => T.neighborFinset u
    S.card + 1 ≤ N.card := by
  intro N
  classical
  have hdisj : Disjoint S N := by
    rw [Finset.disjoint_left]
    intro v hvS hvN
    rw [Finset.mem_biUnion] at hvN
    obtain ⟨u, huS, huv⟩ := hvN
    exact hSindep u huS v hvS ((T.mem_neighborFinset u v).mp huv)
  let Vset : Set α := ((S ∪ N : Finset α) : Set α)
  let H : SimpleGraph Vset := T.induce Vset
  have hH_acyc : H.IsAcyclic :=
    SimpleGraph.IsAcyclic.comap (SimpleGraph.Embedding.induce Vset).toHom
      Subtype.val_injective hT.isAcyclic
  have hV_nonempty : Nonempty Vset := by
    obtain ⟨u, hu⟩ := hSne; exact ⟨⟨u, Finset.mem_union_left N hu⟩⟩
  have htop_conn : (⊤ : SimpleGraph Vset).Connected := connected_top
  obtain ⟨F, hHleF, _, hFtree⟩ :=
    htop_conn.exists_isTree_le_of_le_of_isAcyclic (le_top : H ≤ ⊤) hH_acyc
  have hE_le_F : H.edgeFinset.card ≤ F.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hHleF)
  have hF_card : F.edgeFinset.card + 1 = Fintype.card Vset := hFtree.card_edgeFinset
  have hVcard : Fintype.card Vset = S.card + N.card := by
    simp [Vset, Finset.card_union_of_disjoint hdisj]
  have hH_card : 2 * S.card ≤ H.edgeFinset.card := by
    let Ssub : Finset Vset := Finset.univ.filter fun x => x.val ∈ S
    have hSsub_card : Ssub.card = S.card := by
      have : Ssub.image Subtype.val = S := by
        ext v; constructor
        · intro hv; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
          exact (Finset.mem_filter.mp hx).2
        · intro hv; exact Finset.mem_image.mpr
            ⟨⟨v, Finset.mem_union_left N hv⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, rfl⟩
      rw [← this, Finset.card_image_of_injective _ Subtype.val_injective]
    let f : Vset → Finset (Sym2 Vset) := fun x => H.incidenceFinset x
    have hpair_disj : Set.PairwiseDisjoint (Ssub : Set Vset) f := by
      intro x hx y hy hxy
      change Disjoint (f x) (f y)
      rw [Finset.disjoint_left]
      intro e hex hey
      have hxS : x.val ∈ S := (Finset.mem_filter.mp hx).2
      have hyS : y.val ∈ S := (Finset.mem_filter.mp hy).2
      have hxe : e ∈ H.incidenceSet x := (H.mem_incidenceFinset).mp hex
      have hye : e ∈ H.incidenceSet y := (H.mem_incidenceFinset).mp hey
      have he_eq : e = s(x, y) := by
        induction e using Sym2.ind with
        | _ a b =>
          have hxab := hxe.2
          have hyab := hye.2
          simp only [Sym2.mem_iff] at hxab hyab
          rcases hxab with rfl | rfl <;> rcases hyab with rfl | rfl
          · exact (hxy rfl).elim
          · rfl
          · exact Sym2.eq_swap
          · exact (hxy rfl).elim
      have hadj : H.Adj x y := by
        rw [← SimpleGraph.mem_edgeSet, ← he_eq]; exact hxe.1
      exact hSindep x.val hxS y.val hyS hadj
    have hsub_edges : Ssub.biUnion f ⊆ H.edgeFinset := by
      intro e he
      rw [Finset.mem_biUnion] at he
      obtain ⟨x, _, hxe⟩ := he
      exact H.mem_edgeFinset.mpr ((H.mem_incidenceFinset).mp hxe).1
    have hdeg_ge : ∀ x ∈ Ssub, 2 ≤ (f x).card := by
      intro x hx
      have hxS : x.val ∈ S := (Finset.mem_filter.mp hx).2
      have hdeg_eq : (f x).card = H.degree x := H.card_incidenceFinset_eq_degree x
      rw [hdeg_eq]
      have hsub_n : (T.neighborFinset x.val).card ≤ (H.neighborFinset x).card := by
        have hinj : (T.neighborFinset x.val) ⊆ (H.neighborFinset x).image Subtype.val := by
          intro v hv
          have hvN : v ∈ N := Finset.mem_biUnion.mpr ⟨x.val, hxS, hv⟩
          refine Finset.mem_image.mpr ⟨⟨v, Finset.mem_union_right S hvN⟩, ?_, rfl⟩
          exact (H.mem_neighborFinset x _).mpr ((T.mem_neighborFinset x.val v).mp hv)
        calc
          (T.neighborFinset x.val).card ≤ ((H.neighborFinset x).image Subtype.val).card :=
            Finset.card_le_card hinj
          _ = (H.neighborFinset x).card :=
            Finset.card_image_of_injective _ Subtype.val_injective
      calc
        2 ≤ T.degree x.val := hSdeg x.val hxS
        _ = (T.neighborFinset x.val).card := (T.card_neighborFinset_eq_degree x.val).symm
        _ ≤ (H.neighborFinset x).card := hsub_n
        _ = H.degree x := H.card_neighborFinset_eq_degree x
    calc
      2 * S.card = ∑ _x ∈ Ssub, 2 := by simp [hSsub_card, mul_comm]
      _ ≤ ∑ x ∈ Ssub, (f x).card := Finset.sum_le_sum hdeg_ge
      _ = (Ssub.biUnion f).card := (Finset.card_biUnion hpair_disj).symm
      _ ≤ H.edgeFinset.card := Finset.card_le_card hsub_edges
  omega

omit [Fintype α] in
private lemma walk_getVert_one_takeUntil {G : SimpleGraph α} {a b c : α}
    (w : G.Walk a b) (hc : c ∈ w.support) (hne : a ≠ c) :
    (w.takeUntil c hc).getVert 1 = w.getVert 1 := by
  cases w with
  | nil => simp at hc; exact (hne hc.symm).elim
  | cons h t =>
    unfold Walk.takeUntil
    split_ifs with heq
    · exact (hne heq).elim
    · simp [Walk.getVert]

private lemma secondSmallestDegree_le_one_of_isTree [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hT : G.IsTree) :
    secondSmallestDegree G ≤ 1 := by
  obtain ⟨u, v, huv⟩ := G.exists_edist_eq_ediam_of_finite
  obtain ⟨p, hp_path, hp_len⟩ := hT.connected.exists_path_of_dist u v
  have huv_ne_top : G.edist u v ≠ ⊤ := by
    obtain ⟨q⟩ := hT.connected u v
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top q.length) (G.edist_le q)
  have hediam_ne_top : G.ediam ≠ ⊤ := by rwa [← huv]
  have hdiam_pos : 0 < G.diam := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne α
    have hxy_pos : 1 ≤ G.edist x y := by
      cases h : G.edist x y with
      | top => simp
      | coe n =>
        cases n with
        | zero => exact (hxy (G.edist_eq_zero_iff.mp h)).elim
        | succ k => exact_mod_cast Nat.succ_pos k
    have h1 : (1 : ℕ∞) ≤ G.ediam := hxy_pos.trans G.edist_le_ediam
    have h2 : 1 ≤ G.ediam.toNat := by
      simpa only [ENat.toNat_one] using ENat.toNat_le_toNat h1 hediam_ne_top
    unfold SimpleGraph.diam; omega
  have huv_ne : u ≠ v := by
    intro heq; subst v
    have : G.diam = 0 := by unfold SimpleGraph.diam; rw [← huv, G.edist_self]; simp
    omega
  have hp_diam : p.length = G.diam := by
    rw [hp_len]; unfold SimpleGraph.dist SimpleGraph.diam; rw [huv]
  have hdeg_u : G.degree u ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hcard_gt : 1 < (G.neighborFinset u).card := by
      rw [← G.card_neighborFinset_eq_degree] at hgt; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_gt
    have hau : G.Adj u a := (G.mem_neighborFinset u a).mp ha
    have hbu : G.Adj u b := (G.mem_neighborFinset u b).mp hb
    obtain ⟨w, hwu, hw_ne⟩ : ∃ w, G.Adj u w ∧ w ≠ p.getVert 1 := by
      by_cases h1 : a = p.getVert 1
      · exact ⟨b, hbu, fun hb1 => hab (h1.trans hb1.symm)⟩
      · exact ⟨a, hau, h1⟩
    have hw_not_mem : w ∉ p.support := by
      intro hmem
      let q1 : G.Walk u w := Walk.cons hwu Walk.nil
      let q2 : G.Walk u w := p.takeUntil w hmem
      have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, hwu.ne]
      have hq2 : q2.IsPath := hp_path.takeUntil hmem
      have heq := (hT.existsUnique_path u w).unique hq1 hq2
      have h1 : q2.getVert 1 = p.getVert 1 := walk_getVert_one_takeUntil p hmem hwu.ne
      exact hw_ne ((by simp [q1, Walk.getVert] : q1.getVert 1 = w).symm.trans
        ((congrArg (fun t => t.getVert 1) heq).trans h1))
    let p' : G.Walk w v := Walk.cons hwu.symm p
    have hdist_wv : G.dist w v = p'.length := by
      obtain ⟨r, hr_path, hr_len⟩ := hT.connected.exists_path_of_dist w v
      rw [← hr_len, (hT.existsUnique_path w v).unique hr_path (Walk.IsPath.cons hp_path hw_not_mem)]
    have hle_diam : G.dist w v ≤ G.diam := by
      unfold SimpleGraph.dist SimpleGraph.diam
      exact ENat.toNat_le_toNat G.edist_le_ediam hediam_ne_top
    simp only [p', Walk.length_cons] at hdist_wv; omega
  have hdeg_v : G.degree v ≤ 1 := by
    by_contra hgt; push Not at hgt
    have hcard_gt : 1 < (G.neighborFinset v).card := by
      rw [← G.card_neighborFinset_eq_degree] at hgt; omega
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hcard_gt
    have hav : G.Adj v a := (G.mem_neighborFinset v a).mp ha
    have hbv : G.Adj v b := (G.mem_neighborFinset v b).mp hb
    obtain ⟨w, hwv, hw_ne⟩ : ∃ w, G.Adj v w ∧ w ≠ p.reverse.getVert 1 := by
      by_cases h1 : a = p.reverse.getVert 1
      · exact ⟨b, hbv, fun hb1 => hab (h1.trans hb1.symm)⟩
      · exact ⟨a, hav, h1⟩
    have hw_not_mem : w ∉ p.reverse.support := by
      intro hmem
      let q1 : G.Walk v w := Walk.cons hwv Walk.nil
      let q2 : G.Walk v w := p.reverse.takeUntil w hmem
      have hq1 : q1.IsPath := by rw [Walk.isPath_def]; simp [q1, hwv.ne]
      have hq2 : q2.IsPath := hp_path.reverse.takeUntil hmem
      have heq := (hT.existsUnique_path v w).unique hq1 hq2
      have h1 : q2.getVert 1 = p.reverse.getVert 1 := walk_getVert_one_takeUntil p.reverse hmem hwv.ne
      exact hw_ne ((by simp [q1, Walk.getVert] : q1.getVert 1 = w).symm.trans
        ((congrArg (fun t => t.getVert 1) heq).trans h1))
    let p' : G.Walk w u := Walk.cons hwv.symm p.reverse
    have hdist_wu : G.dist w u = p'.length := by
      obtain ⟨r, hr_path, hr_len⟩ := hT.connected.exists_path_of_dist w u
      rw [← hr_len, (hT.existsUnique_path w u).unique hr_path (Walk.IsPath.cons hp_path.reverse hw_not_mem)]
    have hle_diam : G.dist w u ≤ G.diam := by
      unfold SimpleGraph.dist SimpleGraph.diam
      exact ENat.toNat_le_toNat G.edist_le_ediam hediam_ne_top
    simp only [p', Walk.length_cons, Walk.length_reverse] at hdist_wu; omega
  unfold secondSmallestDegree degreeSequence
  let m : Multiset ℕ := Finset.univ.val.map fun x => G.degree x
  have hsub : ({G.degree u, G.degree v} : Multiset ℕ) ≤ m := by
    have hpair : ({u, v} : Finset α).val ≤ Finset.univ.val :=
      Finset.val_le_iff.mpr (Finset.subset_univ _)
    have hmap := Multiset.map_le_map (f := fun x => G.degree x) hpair
    simpa [m, huv_ne] using hmap
  have hlen : 2 ≤ (m.sort (· ≤ ·)).length := by
    have := Fintype.one_lt_card (α := α)
    simp only [m, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]; omega
  have hcount : 2 ≤ ((m.sort (· ≤ ·)).filter (fun x => decide (x ≤ 1))).length := by
    have heq_m : ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ) = m := by simp
    have h1 : 2 ≤ (Multiset.filter (fun x => x ≤ 1) ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ)).card := by
      rw [heq_m]
      calc
        2 = (Multiset.filter (fun x => x ≤ 1) ({G.degree u, G.degree v} : Multiset ℕ)).card := by
          rw [show ({G.degree u, G.degree v} : Multiset ℕ) = G.degree u ::ₘ G.degree v ::ₘ 0 from rfl,
              Multiset.filter_cons, Multiset.filter_cons]
          simp [hdeg_u, hdeg_v]
        _ ≤ (Multiset.filter (fun x => x ≤ 1) m).card :=
          Multiset.card_le_card (Multiset.filter_le_filter _ hsub)
    have hcoe : (Multiset.filter (fun x => x ≤ 1) ((m.sort (· ≤ ·) : List ℕ) : Multiset ℕ)).card =
        ((m.sort (· ≤ ·)).filter (fun x => decide (x ≤ 1))).length := by
      rw [Multiset.filter_coe]; rfl
    omega
  have hsorted : (m.sort (· ≤ ·)).Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  match hl : m.sort (· ≤ ·) with
  | [] => rw [hl] at hlen; simp at hlen
  | [_] => rw [hl] at hlen; simp at hlen
  | a :: b :: tail =>
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [hl] at hcount hsorted
    by_contra hgt; push Not at hgt
    have hpair := List.pairwise_cons.mp hsorted
    have hpair2 := List.pairwise_cons.mp hpair.2
    have htail_nil : tail.filter (fun x => decide (x ≤ 1)) = [] := by
      rw [List.filter_eq_nil_iff]; intro x hx; have := hpair2.1 x hx; simp; omega
    have hfilter_le : ((a :: b :: tail).filter (fun x => decide (x ≤ 1))).length ≤ 1 := by
      simp only [List.filter_cons, htail_nil]
      have hb_not : decide (b ≤ 1) = false := by simp; omega
      rw [hb_not]
      by_cases ha : decide (a ≤ 1) = true <;> simp [ha]
    omega

end Helpers

/-- WOWII Conjecture 177 holds unconditionally for every nontrivial finite tree. -/
theorem conjecture177.variants.isTree {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hT : G.IsTree) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  classical
  have hσ_le : secondSmallestDegree G ≤ 1 := secondSmallestDegree_le_one_of_isTree G hT
  have hb_eq : b G = (Fintype.card α : ℝ) := b_eq_card_of_isBipartite G hT.isAcyclic.isBipartite
  let L : Finset α := Finset.univ.filter fun v => G.degree v = 1
  have hLs_ge : (L.card : ℝ) ≤ Ls G := by
    let Tsub : Subgraph G := ⊤
    have hspan : Tsub.IsSpanning := fun _ => Set.mem_univ _
    let isoTop : Tsub.coe ≃g G :=
      { toFun := Subtype.val
        invFun := fun x => ⟨x, Set.mem_univ x⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hTsub : IsTree Tsub.coe := isoTop.isTree_iff.mpr hT
    refine card_le_Ls_of_leaf_set G Tsub hspan hTsub L fun v hv => ?_
    have hdeg : G.degree v = 1 := (Finset.mem_filter.mp hv).2
    have hset : Tsub.neighborSet v = G.neighborSet v := by
      ext w; simp [Tsub, Subgraph.neighborSet]
    rw [hset, ← G.coe_neighborFinset v, Set.ncard_coe_finset, G.card_neighborFinset_eq_degree]
    exact hdeg
  have hcard_ge : 2 ≤ Fintype.card α := Fintype.one_lt_card
  have hmain_nat : 2 * G.indepNum + 1 ≤ L.card + Fintype.card α := by
    by_cases hn2 : Fintype.card α = 2
    · obtain ⟨u, v, huv⟩ := exists_pair_ne α
      have h_adj : G.Adj u v := by
        obtain ⟨p⟩ := hT.connected u v
        cases p with
        | nil => exact (huv rfl).elim
        | @cons _ w _ huw _ =>
          have : w = v := by
            by_contra hwv
            have h3 : ({u, v, w} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huv, huw.ne]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm hwv]), Finset.card_singleton]
            have := Finset.card_le_univ ({u, v, w} : Finset α); omega
          rwa [← this]
      have hL_card : L.card = 2 := by
        have hdeg_u : G.degree u = 1 := by
          have hsub : G.neighborFinset u = {v} := by
            ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hux
              have h3 : x = u ∨ x = v := by
                by_contra h; push Not at h
                have : ({u, v, x} : Finset α).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm h.1]),
                      Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
                have := Finset.card_le_univ ({u, v, x} : Finset α); omega
              rcases h3 with rfl | rfl
              · exact (G.loopless.irrefl _ hux).elim
              · rfl
            · rintro rfl; exact h_adj
          rw [← G.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
        have hdeg_v : G.degree v = 1 := by
          have hsub : G.neighborFinset v = {u} := by
            ext x; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
            constructor
            · intro hvx
              have h3 : x = u ∨ x = v := by
                by_contra h; push Not at h
                have : ({u, v, x} : Finset α).card = 3 := by
                  rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm h.1]),
                      Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
                have := Finset.card_le_univ ({u, v, x} : Finset α); omega
              rcases h3 with rfl | rfl
              · rfl
              · exact (G.loopless.irrefl _ hvx).elim
            · rintro rfl; exact h_adj.symm
          rw [← G.card_neighborFinset_eq_degree, hsub, Finset.card_singleton]
        have : L = {u, v} := by
          ext x; simp only [L, Finset.mem_filter, Finset.mem_univ, true_and,
                            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · intro _
            by_contra h; push Not at h
            have : ({u, v, x} : Finset α).card = 3 := by
              rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm h.1]),
                  Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
            have := Finset.card_le_univ ({u, v, x} : Finset α); omega
          · rintro (rfl | rfl) <;> assumption
        rw [this, Finset.card_pair huv]
      have hα_le : G.indepNum ≤ 1 := by
        obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
        have hle : I.card ≤ 1 := by
          by_contra hgt; push Not at hgt
          have : I = {u, v} := by
            apply Finset.eq_of_subset_of_card_le
            · intro x _
              by_contra h; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h
              have : ({u, v, x} : Finset α).card = 3 := by
                rw [Finset.card_insert_of_notMem (by simp [huv, Ne.symm h.1]),
                    Finset.card_insert_of_notMem (by simp [Ne.symm h.2]), Finset.card_singleton]
              have := Finset.card_le_univ ({u, v, x} : Finset α); omega
            · rw [Finset.card_pair huv]; omega
          have huI : u ∈ I := by rw [this]; simp
          have hvI : v ∈ I := by rw [this]; simp
          exact hI.1 huI hvI huv h_adj
        exact hI.2 ▸ hle
      omega
    · have hcard3 : 3 ≤ Fintype.card α := by omega
      obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      obtain ⟨I', hI'_ind, hLI', hle_I⟩ := exists_leaf_absorbing_indep G hT hcard3 I hI.1
      have hI'_card : G.indepNum ≤ I'.card := hI.2 ▸ hle_I
      let S : Finset α := I' \ L
      have hI'_eq : I'.card = L.card + S.card := by
        have := Finset.card_sdiff_add_card_eq_card hLI'
        change (I' \ L).card + L.card = I'.card at this
        change I'.card = L.card + (I' \ L).card
        omega
      by_cases hSne : S.Nonempty
      · have hSdeg : ∀ x ∈ S, 2 ≤ G.degree x := by
          intro x hx
          have hx_not_L : x ∉ L := (Finset.mem_sdiff.mp hx).2
          have hdeg_ne_one : G.degree x ≠ 1 := fun h1 =>
            hx_not_L (Finset.mem_filter.mpr ⟨Finset.mem_univ x, h1⟩)
          have hdeg_pos : 0 < G.degree x := by
            obtain ⟨y, hy⟩ := exists_ne x
            obtain ⟨p⟩ := hT.connected x y
            cases p with
            | nil => exact (hy rfl).elim
            | @cons _ w _ hxw _ =>
              exact Finset.card_pos.mpr ⟨w, (G.mem_neighborFinset x w).mpr hxw⟩
          omega
        have hSindep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := fun x hx y hy hxy =>
          hI'_ind (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 (G.ne_of_adj hxy) hxy
        have hN_ge : S.card + 1 ≤ (S.biUnion fun x => G.neighborFinset x).card :=
          forest_neighbor_card_ge G hT S hSne hSindep hSdeg
        have hN_sub : (S.biUnion fun x => G.neighborFinset x) ⊆ Finset.univ \ I' := by
          intro y hy
          obtain ⟨x, hxS, hxy⟩ := Finset.mem_biUnion.mp hy
          refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, fun hyI => ?_⟩
          exact hI'_ind (Finset.mem_sdiff.mp hxS).1 hyI
            (G.ne_of_adj ((G.mem_neighborFinset x y).mp hxy))
            ((G.mem_neighborFinset x y).mp hxy)
        have hN_le : (S.biUnion fun x => G.neighborFinset x).card ≤ Fintype.card α - I'.card := by
          calc
            (S.biUnion fun x => G.neighborFinset x).card ≤ (Finset.univ \ I').card :=
              Finset.card_le_card hN_sub
            _ = Fintype.card α - I'.card := by
              rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
        have hI'_le_n : I'.card ≤ Fintype.card α := Finset.card_le_univ I'
        omega
      · have hS0 : S.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hSne)
        have hL_le : L.card ≤ Fintype.card α := Finset.card_le_univ L
        have hL_lt : L.card < Fintype.card α := by
          by_contra hge; push Not at hge
          have hLun : L = Finset.univ := Finset.eq_univ_of_card L (le_antisymm hL_le hge)
          obtain ⟨x⟩ := hT.connected.nonempty
          obtain ⟨y, hy⟩ := exists_ne x
          obtain ⟨p⟩ := hT.connected x y
          cases p with
          | nil => exact (hy rfl).elim
          | @cons _ w _ hxw _ =>
            have hdx : G.degree x = 1 := (Finset.mem_filter.mp (show x ∈ L from hLun ▸ Finset.mem_univ x)).2
            have hdw : G.degree w = 1 := (Finset.mem_filter.mp (show w ∈ L from hLun ▸ Finset.mem_univ w)).2
            exact no_adj_leaves_of_card_ge_three G hT.connected hcard3 hdx hdw hxw
        omega
  have hmain_real : 2 * (G.indepNum : ℝ) + 1 ≤ (L.card : ℝ) + (Fintype.card α : ℝ) := by
    exact_mod_cast hmain_nat
  have hσ_real : (secondSmallestDegree G : ℝ) ≤ 1 := by exact_mod_cast hσ_le
  linarith

/-- WOWII Conjecture 177 holds (with equality) for every nontrivial complete graph `⊤`. -/
theorem conjecture177.variants.completeGraph {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α] :
    2 * ((⊤ : SimpleGraph α).indepNum : ℝ) + secondSmallestDegree (⊤ : SimpleGraph α) ≤
      Ls (⊤ : SimpleGraph α) + b (⊤ : SimpleGraph α) := by
  classical
  have hα : (⊤ : SimpleGraph α).indepNum ≤ 1 := by
    obtain ⟨I, hI⟩ := (⊤ : SimpleGraph α).exists_isNIndepSet_indepNum
    have hle : I.card ≤ 1 := by
      by_contra hgt; push Not at hgt
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < I.card)
      exact hI.1 hx hy hxy hxy
    exact hI.2 ▸ hle
  have hσ : secondSmallestDegree (⊤ : SimpleGraph α) ≤ Fintype.card α - 1 := by
    unfold secondSmallestDegree degreeSequence
    let m : Multiset ℕ := Finset.univ.val.map fun x => (⊤ : SimpleGraph α).degree x
    have hall : ∀ x ∈ m.sort (· ≤ ·), x = Fintype.card α - 1 := by
      intro x hx
      have hx_m : x ∈ m := by simpa using hx
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hx_m
      rw [← (⊤ : SimpleGraph α).card_neighborFinset_eq_degree]
      have : (⊤ : SimpleGraph α).neighborFinset v = Finset.univ.erase v := by
        ext w; simp [ne_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
    have hlen : 2 ≤ (m.sort (· ≤ ·)).length := by
      have := Fintype.one_lt_card (α := α)
      simp only [m, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]; omega
    match hl : m.sort (· ≤ ·) with
    | [] => rw [hl] at hlen; simp at hlen
    | [_] => rw [hl] at hlen; simp at hlen
    | a :: b :: tail =>
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      exact (hall b (by rw [hl]; simp)).le
  have hb_ge : (2 : ℝ) ≤ b (⊤ : SimpleGraph α) := two_le_b_of_nontrivial (⊤ : SimpleGraph α)
  -- Star spanning tree centered at `c` has at least `n - 1` leaves!
  obtain ⟨c⟩ := (inferInstance : Nonempty α)
  let star : Subgraph (⊤ : SimpleGraph α) :=
    { verts := Set.univ
      Adj := fun x y => x ≠ y ∧ (x = c ∨ y = c)
      adj_sub := fun h => h.1
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩ }
  have hspan : star.IsSpanning := fun _ => Set.mem_univ _
  have hstar_tree : IsTree star.coe := by
    constructor
    · refine ⟨fun x y => ?_⟩
      by_cases hx : x.val = c
      · by_cases hy : y.val = c
        · have : x = y := Subtype.ext (hx.trans hy.symm); rw [this]
        · exact SimpleGraph.Adj.reachable ⟨fun h => hy (h ▸ hx), Or.inl hx⟩
      · by_cases hy : y.val = c
        · exact SimpleGraph.Adj.reachable ⟨fun h => hx (h ▸ hy), Or.inr hy⟩
        · have hxc : star.coe.Adj x ⟨c, Set.mem_univ c⟩ := ⟨hx, Or.inr rfl⟩
          have hcy : star.coe.Adj ⟨c, Set.mem_univ c⟩ y := ⟨fun h => hy h.symm, Or.inl rfl⟩
          exact hxc.reachable.trans hcy.reachable
    · intro v p hp
      have hdeg1 : ∀ w : star.verts, w.val ≠ c → (star.coe.neighborSet w).Subsingleton := by
        intro w hw a ha b hb
        apply Subtype.ext
        have h1 : a.val = c := by rcases ha.2 with h | h; exact (hw h).elim; exact h
        have h2 : b.val = c := by rcases hb.2 with h | h; exact (hw h).elim; exact h
        exact h1.trans h2.symm
      by_cases hv : v.val = c
      · have hsnd_ne : p.snd.val ≠ c := by
          have := (p.adj_snd hp.not_nil).1
          intro heq; exact this (hv.trans heq.symm)
        have hmem : p.snd ∈ p.support := p.getVert_mem_support 1
        have hne_v : p.snd ≠ v := (p.adj_snd hp.not_nil).ne.symm
        exact hp.isTrail.notMem_support_of_subsingleton_neighborSet hne_v hne_v (hdeg1 _ hsnd_ne) hmem
      · have := hdeg1 v hv (p.adj_snd hp.not_nil) (p.adj_penultimate hp.not_nil).symm
        exact hp.snd_ne_penultimate this
  have hLs_ge : ((Fintype.card α - 1 : ℕ) : ℝ) ≤ Ls (⊤ : SimpleGraph α) := by
    have hcard_eq : (Finset.univ.erase c).card = Fintype.card α - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ c), Finset.card_univ]
    rw [← hcard_eq]
    refine card_le_Ls_of_leaf_set (⊤ : SimpleGraph α) star hspan hstar_tree (Finset.univ.erase c) fun v hv => ?_
    have hvc : v ≠ c := (Finset.mem_erase.mp hv).1
    have hset : star.neighborSet v = {c} := by
      ext w
      simp only [Subgraph.neighborSet, Set.mem_ofPred_eq, Set.mem_singleton_iff, star]
      constructor
      · rintro ⟨_, hw⟩
        rcases hw with rfl | rfl
        · exact (hvc rfl).elim
        · rfl
      · rintro rfl; exact ⟨hvc, Or.inr rfl⟩
    rw [hset, Set.ncard_singleton]
  have hα_r : ((⊤ : SimpleGraph α).indepNum : ℝ) ≤ 1 := by exact_mod_cast hα
  have hσ_r : (secondSmallestDegree (⊤ : SimpleGraph α) : ℝ) ≤ (Fintype.card α : ℝ) - 1 := by
    have h1 : (secondSmallestDegree (⊤ : SimpleGraph α) : ℝ) ≤ ((Fintype.card α - 1 : ℕ) : ℝ) := by
      exact_mod_cast hσ
    have hn : 1 ≤ Fintype.card α := Fintype.card_pos
    rwa [Nat.cast_sub hn, Nat.cast_one] at h1
  have hLs_r : (Fintype.card α : ℝ) - 1 ≤ Ls (⊤ : SimpleGraph α) := by
    have hn : 1 ≤ Fintype.card α := Fintype.card_pos
    have : ((Fintype.card α - 1 : ℕ) : ℝ) = (Fintype.card α : ℝ) - 1 := by
      rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  linarith

end WrittenOnTheWallII.GraphConjecture177
