import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_127475__k13_aux
/- SPDX-License-Identifier: Apache-2.0
   Checker and bridge adapted from open-goat/pequalnp-proofs pull request #141322
   (V_meta_126997__k12.lean) by MiguelTorresPerez, as used in the merged V_meta_127264__k13.lean
   (odinfree). Namespace and row payload changed. Counted-NOT split (ZB, ZcE, Zdu) added. -/
open PEqualNP.CircuitLowerBounds
abbrev Sig := BitVec 64
abbrev Row := Fin 64
def zero : Sig := 0
def one : Sig := BitVec.allOnes 64
def neg (a : Sig) : Sig := ~~~a
def bin (d : Nat) (a b : Sig) : Sig :=
  if d = 0 then a &&& b else if d = 1 then a ||| b else if d = 2 then a &&& ~~~b else ~~~a &&& b
def proper (a : Sig) : Prop := a ≠ zero ∧ a ≠ one
def allowed (u : Bool) (d : Nat) : Prop := d < 2 ∨ (u = true ∧ d < 4)
def ZbP (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
lemma ZX {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
lemma Zin {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (ZbP d) b a := by
  rcases ZX h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, ZbP, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
lemma ZoT {u d} (h : allowed u d) : allowed u (ZbP d) ∧ ZbP (ZbP d) = d := by
  rcases ZX h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def ZT (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ ZT u target k (insert (bin d a b) U)
lemma ZT.stop {u} {target : Sig} (hp : proper target) : ZT u target 0 {target} := ⟨rfl, hp⟩
lemma ZT.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZT u target k (insert (bin d a b) U)) :
    ZT u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
lemma ZT.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), ZT u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (ZT.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : ZT u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (ZT.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : ZT u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma ZcV {u target k S} (h : ZT u target k S) : ∀ a ∈ S, proper a := by
  induction h using ZT.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma ZoU {u target k S} (h : ZT u target k S) : S.card ≤ k + 1 := by
  induction h using ZT.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma Zas (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma ZaC (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma Zai (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma Zau (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
lemma Zap {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
lemma ZbD (a : Sig) : nrm false a = a := rfl
lemma ZsD (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Zai, Bool.not_true]
lemma ZoV {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
lemma Zio (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
lemma ZjA (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, Zai, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, Zio]
lemma ZbT {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
lemma ZjX {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact ZbT h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
lemma ZaP (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
lemma ZoW (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply Zap
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, ZaP, ha, hb, Zau, Zai, Bool.and_true, Bool.and_false,
        Bool.or_false, Bool.or_true, Bool.false_eq_true, ite_true, ite_false] <;>
      cases bit i a <;> cases bit i b <;> rfl
def gv (w : List Sig) (g : Gate) : Sig :=
  let xs := g.inputs.map (fun i => w.getD i zero)
  match g.op with
  | .and => xs.foldr (prime false) one
  | .or => xs.foldr (prime true) zero
  | .not => neg (xs.headD zero)
  | _ => zero
def execute : List Gate → List Sig → List Sig
  | [], w => w
  | g :: gs, w => execute gs (w ++ [gv w g])
def represented (w : List Sig) (v : Sig) : Prop := v ∈ w ∨ ¬proper v
def ZaG (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma Zip (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply Zap <;> intro i <;>
    simp only [Zau, Zas, ZaC, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma ZqU : neg zero = one ∧ neg one = zero := by decide
private lemma Zcm {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma ZjB {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := Zip a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := Zip b
  by_cases he : a = b
  · subst b
    left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases Zcm ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases Zcm hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases ZX hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
lemma ZcW (a : Sig) : nrm true a ≠ one := by
  intro h
  have := ZsD a
  rw [h, ZaC] at this
  exact Bool.noConfusion this
lemma ZgR {u w a b} (d : Bool) (ha : ZaG u w a) (hb : ZaG u w b) :
    ZaG u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := ZjB (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold ZaG
    simp only [ZbD] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := ZoW d a b
    unfold ZaG
    rw [eq]
    exact ZjB e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨ZcW a, ZcW b⟩)
lemma ZaS {u w} {v : Sig} (h : v = zero ∨ v = one) : ZaG u w v := by
  refine Or.inr fun hp => ?_
  have := ZjX hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma ZcF {u} (w : List Sig) (i : Nat) : ZaG u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact ZaS (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
lemma ZqV {w a} (h : ZaG true w a) : ZaG true w (neg a) := by
  unfold ZaG
  rwa [ZjA]
def ZF (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma ZqW (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → ZF g = false) :
    ZaG u (w.map (nrm u)) (gv w g) ∨ (ZF g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : ZaG u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply Zap
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, ZaP, ZaC, Bool.and_true]; simp only [ite_true, ZaP, Zas, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (ZaS (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (ZcF w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact ZgR d (ZcF w i) (ZcF w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact ZaS (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, ZqU]))
    | cons i l => exact ZqV (ZcF w i)
private lemma ZoX {u target} {w : List Sig} {z : Sig} {k S c} (h : ZT u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ ZT u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := ZcV h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : ZT u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
          exact (List.mem_append.mp (sub v hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
        have hf : bin d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_, _, Nat.le_refl _, ZT.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma ZoY (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (Zas _).symm
  | some a => rfl
private lemma ZsE (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, ZoY]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact ZaC _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [ZaP]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact Zas _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [ZaP]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [Zai, Zas]
    | cons a l => exact Zai _ _
private lemma Ziq (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, ZsE i g w (hg g (List.mem_cons_self ..))]
abbrev Zs (R : Type) := R → Bool
def inv {R} (a : Zs R) : Zs R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Zs R) : Zs R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Zs R) : Zs R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Zu {R} (a : Zs R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Zs R) : Nat := by
  classical exact if Zu a then 1 else 0
noncomputable def mass {R} (xs : List (Zs R)) : Nat := (xs.map cost).sum
def Zn {R} (u : Bool) (pool : List (Zs R)) (v : Zs R) : Prop :=
  v ∈ pool ∨ Zu v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Zs R)) := ∀ a ∈ xs, Zn u pool a
def ZA {R} (u : Bool) (roots : List (Zs R)) : Nat → List (Zs R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Zs R)) (a b : Zs R), ZA u roots p bank ∧ Zn u bank a ∧
      Zn u bank b ∧ c = combine op a b :: bank
lemma ZA.start {R u} {roots : List (Zs R)} : ZA u roots 0 roots := rfl
lemma ZA.two {R u} {roots : List (Zs R)} {p bank a b} (op : Bool) (h : ZA u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) : ZA u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
lemma ZA.ind {R u} {roots : List (Zs R)} {motive : ∀ p bank, ZA u roots p bank → Prop}
    (start : motive 0 roots ZA.start)
    (two : ∀ {p bank a b} (op : Bool) (h : ZA u roots p bank) (ha : Zn u bank a)
      (hb : Zn u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (ZA.two op h ha hb))
    {p bank} (h : ZA u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Zs R) : Nat → List (Zs R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Zs R) (rest : List (Zs R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
lemma Run.stop {R u} {goal : Zs R} : Run u goal 0 [goal] := List.Perm.refl _
lemma Run.perm {R u} {goal : Zs R} {s : Nat} {xs zs : List (Zs R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
lemma Run.two {R u} {goal : Zs R} {s : Nat} {a b : Zs R} {rest : List (Zs R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
lemma Run.ind {R u} {goal : Zs R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
lemma Zbj {R} (a : Zs R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
lemma ZgS {R} (a : Zs R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
lemma Zax {R} {a : Zs R} (h : Zu a) : Zu (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
lemma ZaN {R} (a : Zs R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
lemma Zdi {R} (a : Zs R) : cost (inv a) = cost a := by
  have : Zu (inv a) ↔ Zu a := ⟨fun h => ZaN a ▸ Zax h, Zax⟩
  by_cases h : Zu a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Zu (inv a) from fun x => h (this.mp x), ite_false]
lemma ZaQ {R u} {bank : List (Zs R)} {a} (hu : u = true) (h : Zn u bank a) : Zn u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (ZaN a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (Zax h))
  · exact Or.inl h
lemma ZhN {R} {a b : Zs R} (op) (h : Zu a) (g : Zu b) : Zu (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
lemma ZhO {R u} (op) {a b : Zs R} {bank}
    (h : Zu a ∨ Zu b) (ha : Zn u bank a) (hb : Zn u bank b) : Zn u bank (combine op a b) := by
  rcases h with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.false_and]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.true_and] using hb
    · simpa only [combine, ite_true, Bool.false_or] using hb
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.true_or]⟩)
  · cases op <;> cases v
    · exact Or.inr (Or.inl ⟨false, by funext x; simp only [combine, Bool.false_eq_true, ite_false, Bool.and_false]⟩)
    · simpa only [combine, Bool.false_eq_true, ite_false, Bool.and_true] using ha
    · simpa only [combine, ite_true, Bool.or_false] using ha
    · exact Or.inr (Or.inl ⟨true, by funext x; simp only [combine, ite_true, Bool.or_true]⟩)
lemma ZaD {R u} {bank v} (w : Zs R) (h : Zn u bank v) : Zn u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
lemma ZjY {R u} (roots : List (Zs R)) {p bank a b} (op) (hp : ZA u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZA u roots q next ∧ Zn u next (combine op a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Zu a ∨ Zu b
  · refine ⟨p, bank, hp, ZhO op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Zu a <;> by_cases cb : Zu b
    · simp only [cost, ca, cb, ZhN op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Zu a := fun h => c (Or.inl h)
    have cb : ¬Zu b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, ZA.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => ZaD _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
lemma Zdv {R u} {bank : List (Zs R)} {d a b} (hd : allowed u d) (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Zn u bank x ∧ Zn u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases ZX hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, ZaQ hu hb, rfl, Zdi b⟩
  · exact ⟨false, inv a, b, rfl, ZaQ hu ha, hb, Zdi a, rfl⟩
lemma ZcX {R u} (roots : List (Zs R)) {p bank a b} (d) (hd : allowed u d) (hp : ZA u roots p bank)
    (ha : Zn u bank a) (hb : Zn u bank b) :
    ∃ q next, ZA u roots q next ∧ Zn u next (comb d a b) ∧
      (∀ v, Zn u bank v → Zn u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := Zdv hd ha hb
  rw [e, ← cx, ← cy]
  exact ZjY roots op hp hx hy
lemma Zay {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
lemma contraction {R u} {goal : Zs R} (nc : ¬Zu goal) {s ws}
    (h : Run u goal s ws) (roots : List (Zs R)) {p bank}
    (hp : ZA u roots p bank) (hs : supply u bank ws) :
    ∃ q next, ZA u roots q next ∧ Zn u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := ZcX roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases Zay hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (Zay hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := ZgS a (kept kb b rest) ka
    have hlen' := ZgS b rest kb
    rw [Zbj] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [Zbj, Zbj]
    omega
def observe (a : Sig) : Zs Row := fun r => bit r a
def table (f : Zs Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
lemma Zaz (f : Zs Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
lemma Zbm (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact Zaz (observe v) ⟨j, hj⟩
lemma ZhP (f : Zs Row) : observe (table f) = f := by funext r; exact Zaz f r
lemma ZjC (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact Zai _ _
lemma ZfX (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, Zau, comb]; split_ifs <;> rfl
lemma ZbU {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
lemma ZaE {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
lemma ZaO (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma ZaH (a b : Sig) (U : Finset Sig) :
    (if decide (a ∈ U) then insert a (if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b)
      else if decide (b ∈ U) then insert b ((U.erase a).erase b) else (U.erase a).erase b) = U := by
  ext j
  by_cases aa : a ∈ U <;> by_cases bb : b ∈ U
  · simp only [decide_eq_true aa, decide_eq_true bb, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2)),
           fun hj => if ha : j = a then Or.inl ha else if hb : j = b then Or.inr (Or.inl hb) else Or.inr (Or.inr ⟨hb, ha, hj⟩)⟩
  · simp only [decide_eq_true aa, decide_eq_false bb, ite_true, Bool.false_eq_true, ite_false, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun ha => ha ▸ aa) (fun h => h.2.2),
           fun hj => if ha : j = a then Or.inl ha else Or.inr ⟨fun hb => bb (hb ▸ hj), ha, hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_true bb, Bool.false_eq_true, ite_false, ite_true, Finset.mem_insert, Finset.mem_erase]
    exact ⟨fun h => h.elim (fun hb => hb ▸ bb) (fun h => h.2.2),
           fun hj => if hb : j = b then Or.inl hb else Or.inr ⟨hb, fun ha => aa (ha ▸ hj), hj⟩⟩
  · simp only [decide_eq_false aa, decide_eq_false bb, Bool.false_eq_true, ite_false, Finset.mem_erase]
    exact ⟨fun ⟨_, _, hj⟩ => hj, fun hj => ⟨fun hb => bb (hb ▸ hj), fun ha => aa (ha ▸ hj), hj⟩⟩
lemma ZqX {u} {T : Sig} {k S} (h : ZT u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using ZT.ind generalizing v with
  | stop hp =>
    have eq : [T].Perm v := by apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_singleton T) hv; rw [eqv]; ext x; simp only [List.mem_toFinset, List.mem_singleton, Finset.mem_singleton]
    exact Run.perm (eq.map _) Run.stop
  | @binary k U a b d hd ha hb hab fresh _ ih =>
    let rest := ((U.erase a).erase b).toList
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let mid := kept kb b rest
    let tail := kept ka a mid
    have er : rest.toFinset = (U.erase a).erase b := Finset.toList_toFinset _
    have ar : a ∉ rest := fun h => Finset.notMem_erase a U (Finset.mem_erase.mp (Finset.mem_toList.mp h)).2
    have br : b ∉ rest := fun h => Finset.notMem_erase b (U.erase a) (Finset.mem_toList.mp h)
    have hr : rest.Nodup := Finset.nodup_toList _
    have bm := ZaE kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := ZaE ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [ZaO, ZaO, er]
      exact ZaH a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, ZbU, ZbU, ZfX] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
lemma ZoZ (f : Zs Row) : table (inv f) = neg (table f) := by
  rw [← Zbm (neg (table f)), ZjC, ZhP]
lemma Zjl (d : Bool) (f g : Zs Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply Zap; intro r; rw [Zaz, ZaP, Zaz, Zaz]; cases d <;> rfl
lemma Zbn {u} {bank : List (Zs Row)} {a} (h : Zn u bank a) :
    ZaG u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply ZaS
    cases b
    · exact Or.inl (Zap fun i => (Zaz _ i).trans (Zas i).symm)
    · exact Or.inr (Zap fun i => (Zaz _ i).trans (ZaC i).symm)
  · have := ZoZ a
    refine Or.inl ?_
    rw [← ZjA, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
lemma ZfY {u} {roots : List (Zs Row)} {p bank}
    (h : ZA u roots p bank) {T k S} (run : ZT u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ ZT u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using ZA.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, Zjl] at sub
    have rep := ZgR d (Zbn ha) (Zbn hb)
    obtain ⟨k', S', hk, run', sub'⟩ := ZoX (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def Zaf (a : Sig) : Bool := !(bit 0 a)
lemma ZsF {u} {w : List Sig} (h : w.all Zaf = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact ZoV (by have hw := List.all_eq_true.mp h a ha; simp only [Zaf, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
lemma ZjZ {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : Zaf T = true) (nR : roots.all Zaf = true)
    (h : ZA u (roots.map observe) p bank) (hit : Zn u bank (observe T)) :
    ∃ k S, k ≤ p ∧ ZT u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := Zbn hit
  rw [Zbm] at hm
  unfold ZaG at hm
  rw [ZoV (by simp only [Zaf, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := ZfY h (ZT.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, Zbm, List.map_id']
  rw [e, ZsF nR] at hs
  exact hs
lemma ZaY {u T k S} (h : ZT u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [Zau, Zau, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
lemma Zir {u T k S} (h : ZT u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := ZaY h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
lemma Zco {u T k S} (h : ZT u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using ZT.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [Zau] at hp hn
      subst none
      rcases ZX hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
      · simp only [ite_true, Bool.and_eq_true, Bool.and_eq_false_iff] at hp hn
        rcases hn with hn | hn
        · exact ⟨a, Finset.mem_insert_self .., hp.1, hn⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp.2, hn⟩
      · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true, Bool.or_eq_false_iff] at hp hn
        rcases hp with hp | hp
        · exact ⟨a, Finset.mem_insert_self .., hp, hn.1⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), hp, hn.2⟩
      · exact Bool.noConfusion h
      · exact Bool.noConfusion h
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hp, hn⟩
def Zsb (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, ZA u (roots.map observe) p bank → Zn u bank (observe T) → L ≤ p
def Zv (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬ZT u T k S
def Zcq (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
lemma Zdj {u roots T L} (hp : proper T) (nT : Zaf T = true) (nR : roots.all Zaf = true)
    (essential : ∀ a ∈ roots, Zcq T roots a)
    (noRun : Zv u T L roots.toFinset) : Zsb u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := ZjZ hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact Zir run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
lemma ZaZ {v : Sig} (hv : proper v) : ¬Zu (observe v) := by
  rintro ⟨b, h⟩
  have hr : ZaG false [] v := by
    apply ZaS
    cases b
    · exact Or.inl (Zap fun i => (congrFun h i).trans (Zas i).symm)
    · exact Or.inr (Zap fun i => (congrFun h i).trans (ZaC i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
lemma Zpa (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
lemma Zka (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def Zcr (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
def xN : Nat → Nat
  | 0 => 12297829382473034410
  | 1 => 14757395258967641292
  | 2 => 17361641481138401520
  | 3 => 18374966859414961920
  | 4 => 18446462603027742720
  | _ => 18446744069414584320
def nb (o a b : Nat) : Nat :=
  bif Nat.beq o 0 then Nat.land a b else bif Nat.beq o 1 then Nat.lor a b else
    bif Nat.beq o 2 then Nat.xor a (Nat.land a b) else Nat.xor b (Nat.land a b)
lemma Zw (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
lemma ZQ (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
lemma Zal (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
lemma ZaT (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
lemma nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
lemma ZaI (w p : Nat) : Zcr w (Nat.pow 2 p) = w.testBit p := by
  unfold Zcr
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [ZQ, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
lemma ZfZ (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply Zap; intro r; rw [Zau, Zw, Zw, Zw]
  by_cases h0 : o = 0
  · subst h0; exact ZQ a b _
  by_cases h1 : o = 1
  · subst h1; exact Zal a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [ZaT, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [ZaT, ZQ]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
lemma ZqY (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
lemma Zpb : W full = one := by
  apply Zap; intro r; rw [Zw, ZaC]; revert r; decide +kernel
lemma ZcG {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def Zag (R : List Nat) : List Sig := R.map fun i => W (xN i)
def ZY (u : Bool) (R : List Nat) (T L : Nat) : Prop := Zsb u (Zag R) (W T) L
def Zz (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (Zag R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev Zxy (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ Zaf (W T) = true ∧ (Zag R).Nodup ∧ (Zag R).all Zaf = true ∧
  (∀ a ∈ Zag R, Zcq (W T) (Zag R) a) ∧ proper (W T)
lemma ZbE {T R E} (h : Zz T R E = true) : Zxy T R := by
  simp only [Zz, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ Zag R, Zcq (W T) (Zag R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [Zw, Zw]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [Zw, Zw]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (Zw 0 T).trans h0; simp only [Zaf, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (Zw 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [Zaf, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, Zas, Zas] at hd; exact hd rfl
      · intro hh; rw [hh, ZaC, ZaC] at hd; exact hd rfl
lemma Zxz {u T R E K} (hB : Zz T R E = true) (h : Zv u (W T) K (Zag R).toFinset) :
    ZY u R T (K + 1) := by
  have b := ZbE hB
  exact Zdj b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
lemma Zbq : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def Zaj (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
lemma Zbk {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
lemma Zpc {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (Zaj ws a b d ka kb).length ≤ cap →
      Zv u T (cap - 1) (Zaj ws a b d ka kb).toFinset) :
    Zv u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using ZT.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := ZcV tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, Zbk (hn.erase _) b, Zbk hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [ZaO, ZaO, er, he, her]
      exact ZaH a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := ZaE kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (Zaj ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, ZaE ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (Zaj ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := ZoU tail
    have len : (Zaj ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def ZbV (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def Zac (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def ZO (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def Zab (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
lemma ZbW (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zab rest a b z ka kb).map W).toFinset = (Zac rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
lemma Zdw (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (Zab rest a b z ka kb).length = (Zac rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [Zab, Zac, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
lemma Zkb {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ Zab rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [Zab, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
lemma ZgT {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (Zac rest a b z ka kb).Nodup) :
    ((Zab rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((Zab rest a b z ka kb).map W).toFinset.card = (Zac rest a b z ka kb).length := by
    rw [ZbW, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, Zdw]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
lemma Zbw : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (Zbw h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
lemma Zis {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
  induction l with
  | nil => exact ⟨List.Pairwise.nil, fun _ h => by cases h⟩
  | cons x l ih =>
    cases l with
    | nil => simp only [asc, Nat.blt_eq] at h; exact ⟨List.pairwise_singleton _ _, fun v hv => by rw [List.mem_singleton.mp hv]; exact h⟩
    | cons y l =>
      simp only [asc, Bool.and_eq_true, Nat.blt_eq] at h
      obtain ⟨i1, i2⟩ := ih h.2
      have hy := List.pairwise_cons.mp i1
      refine ⟨List.pairwise_cons.mpr ⟨fun v hv => ?_, i1⟩, fun v hv => ?_⟩
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1
        · exact h.1.trans (hy.1 v hv)
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact h.1.trans (i2 y (List.mem_cons_self ..))
        · exact i2 v hv
lemma ZgU {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := Zis h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => ZcG (h2 x hx) (h2 y hy) e⟩
def Zr (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Zv u (W T) k (s.map W).toFinset
lemma Zt (u T k) : Zr u T k [] := fun _ h => by cases h
lemma Zcn {u T k D1 D2} (h1 : Zr u T k D1) (h2 : Zr u T k D2) : Zr u T k (D1 ++ D2) := by
  intro st hst; rcases List.mem_append.mp hst with h | h
  · exact h1 st h
  · exact h2 st h
private lemma Zav {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || ZO z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || ZO z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact Zpb))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
lemma Zx {u R T E K W'} (hB : Zz T R E = true) (hI : Zr u T K W')
    (h : W'.contains (R.map xN) = true) : ZY u R T (K + 1) := by
  apply Zxz hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [Zag, List.map_map, Function.comp_def] using this
def Zl {R S : Type} (rows : S → R) (a : Zs R) : Zs S := fun r => a (rows r)
lemma ZhQ {R S : Type} (rows : S → R) (k : Bool) (a : Zs R) (ws) :
    (kept k a ws).map (Zl rows) = kept k (Zl rows a) (ws.map (Zl rows)) := by cases k <;> rfl
lemma Zbo {R S : Type} (rows : S → R) (d) (a b : Zs R) :
    Zl rows (comb d a b) = comb d (Zl rows a) (Zl rows b) := by unfold comb; split_ifs <;> rfl
lemma Zit {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (Zl rows goal) s (ws.map (Zl rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, ZhQ, Zbo] at ih ⊢; exact Run.two op hd ka kb ih
lemma Zdx {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Zu (Zl rows goal)) {roots : List (Zs S)} {p bank L}
    (hp : ZA u roots p bank) (hs : supply u bank (ws.map (Zl rows)))
    (hl : ∀ q bs, ZA u roots q bs → Zn u bs (Zl rows goal) → L ≤ q) :
    L + mass (ws.map (Zl rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (Zit rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev ZH := Nat × Nat × List Nat × Bool
def Zf (u : Bool) (R : List Nat) (T : Nat) (s : ZH) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ Zag R, Zn u (roots.map observe) (Zl f (observe a))) ∧
    ¬Zu (Zl f (observe (W T))) ∧
    ∀ p bank, ZA u (roots.map observe) p bank → Zn u bank (Zl f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def Zdy : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && Zdy xs
lemma Zpd {l : List Nat} (h : Zdy l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [Zdy, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def Zbr : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => Zbr vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
lemma ZbX (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
lemma ZqZ (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    Zbr vs w r < 64 := by
  induction vs generalizing w r with
  | nil => exact hw
  | cons v vs ih =>
    apply ih _ _ _ (fun x hx => hv x (List.mem_cons_of_mem v hx))
    have hv6 : v < 6 := hv v (List.mem_cons_self ..)
    change Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0) < 2 ^ 6
    refine Nat.or_lt_two_pow hw ?_
    split_ifs
    · exact Nat.pow_lt_pow_right (by omega) hv6
    · decide
lemma Zbx (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (Zbr vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [Zbr, ih _ _ hni, Zal, ZbX, decide_eq_false hne, Bool.and_false, Bool.or_false]
lemma Ziu (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (Zbr vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [Zbr, List.getElem_cons_zero]
      rw [Zbx vs _ _ v hv_not, Zal, ZbX, hw v (List.mem_cons_self ..), Zka, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [Zbr, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [Zal, ZbX, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def Ziv (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  Zdy vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := Zbr vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
lemma Zo {u R T E R' E' G d L vs w flip} (_hB : Zz T R E = true) (hB' : Zz G R' E' = true)
    (hL : ZY u R' G L) (h : Ziv u R T R' G d vs w flip = true) : Zf u R T (d, L, vs, flip) := by
  have b' := ZbE hB'
  simp only [Ziv, Zpa, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := Zpd hnd
  let f : Row → Row := fun r => ⟨Zbr vs w r.val, ZqZ vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := Zw _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ Zag R, Zn u ((Zag R').map observe) (Zl f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : Zl f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, Zw, Zbq ⟨vs[j], hi6⟩ (f r), Zbq ⟨j, hj6⟩ r]
        exact Ziu vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : Zl f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, Zbq ⟨i, hi6⟩ (f r)]
        exact Zbx vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, Zag R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : Zl f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zw]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact ZaZ b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zl f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zw]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => ZaZ b'.2.2.2.2.2 (by rw [← ZaN (observe (W G))]; exact Zax hc)
  · cases flip
    · have obs : Zl f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, Zw]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : Zl f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, Zw]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := ZaQ hu ha
      rw [ZaN] at ha'
      exact hL p bank hrp ha'
def av (u : Bool) (d : Nat) (P : List Nat) (v : Nat) : Bool :=
  let m := Nat.land v d
  Nat.beq m 0 || Nat.beq m d || P.any (fun x => Nat.beq x m || (u && Nat.beq x (Nat.xor d m)))
def cn (d v : Nat) : Nat :=
  let m := Nat.land v d
  bif Nat.beq m 0 || Nat.beq m d then 1 else 0
def sumc (d : Nat) : List Nat → Nat
  | [] => 0
  | v :: l => Nat.add (cn d v) (sumc d l)
def Ziw (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => Ziw u (bif ZbV u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def Zix (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Zs Row := Zl f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Zs Row)) (P : List Nat) : Prop := ∀ v ∈ P, Zn u bank (RF f v)
lemma Zby (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := Zw _ _
lemma Zga {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [Zw] at h; rw [Zby, Zby]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
lemma Zgb {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [Zby]; exact Nat.zero_testBit _
lemma Zpe {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
lemma Zvu {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [Zw] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [Zby, Zby]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
lemma Zkc {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Zu (RF f v) := by
      rw [← Zga dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, Zgb]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, Zpe dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
lemma ZxA {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Zn u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← Zga dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, Zgb]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, Zpe dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, Zvu dom] at e
    have e' := ZaQ hu e; rwa [ZaN] at e'
lemma Zpf {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : ZbV u o = true) (hr : ZA u roots p bank) (hP : PS u f bank P)
    (ha : Zn u bank (RF f a)) (hb : Zn u bank (RF f b)) :
    ∃ next, ZA u roots (p + 1) next ∧ PS u f next P ∧ Zn u next (RF f (nb o a b)) ∧ ∀ v, Zn u bank v → Zn u next v := by
  obtain ⟨e, he, heq⟩ := ZqY u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [ZfZ, heq, ZfX, Zbo]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := Zdv (d := e) he ha hb
  refine ⟨_, ZA.two op hr hx hy, fun v hv => ZaD _ (hP v hv), ?_, fun v hv => ZaD _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
lemma ZjD {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Zn u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, Zgb⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
lemma Zpg {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : ZA u roots p bank)
    (hP : PS u f bank P) : ∃ next, ZA u roots (p + cs.length) next ∧ PS u f next (Ziw u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, ZA u roots (p + 1) next ∧ PS u f next (bif ZbV u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : ZbV u c.1
      · refine ⟨_, ZA.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => ZaD _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := Zpf c.1 _ _ ho hr hP (ZjD hP c.2.1) (ZjD hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev ZP := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def Zaq (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then Zaq u d P vs (Nat.add acc 1)
    else if avD u d P m then Zaq u d P vs acc
    else none
def ZbF (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def Zgc (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : ZP) : Bool :=
  match Zaq u c.1 c.2.2.2 rest 0 with
  | none => false
  | some s0 =>
    let ma := Nat.land a c.1
    let ca := Nat.beq ma 0 || Nat.beq ma c.1
    if ka && !(ca || avD u c.1 c.2.2.2 ma) then false else
    let mb := Nat.land b c.1
    let cb := Nat.beq mb 0 || Nat.beq mb c.1
    if kb && !(cb || avD u c.1 c.2.2.2 mb) then false else
    let mz := Nat.land z c.1
    let cz := Nat.beq mz 0 || Nat.beq mz c.1
    let sum := Nat.add s0 (Nat.add (bif cz then 1 else 0) (Nat.add (bif ka && ca then 1 else 0) (bif kb && cb then 1 else 0)))
    if cz || avD u c.1 c.2.2.2 mz then Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 sum)
    else (ca || avD u c.1 c.2.2.2 ma) && (cb || avD u c.1 c.2.2.2 mb) &&
      Nat.blt (Nat.add (Nat.add k c.2.2.1) 1) (Nat.add c.2.1 sum)
lemma Zbz {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Zn u bank (RF f v) :=
  ZxA dom hP (by simpa only [av, avD] using h)
lemma Zbs {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), Zaq u d P l acc = some s0 →
      (∀ v ∈ l, Zn u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [Zaq, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold Zaq at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := Zbs dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact Zbz dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := Zbs dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact Zbz dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
lemma ZjE {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, Zbj]; exact Nat.add_le_add (Zkc dom v) ih
lemma ZgV {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Zs Row)) :
    ZbF d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [ZbF, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (Zkc dom a) _
lemma ZjF (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((Zac rest a b z ka kb).map observe).map (Zl f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def ZbM (u : Bool) (_R : List Nat) (T : Nat) (c : ZP) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Zs Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Zu (Zl f (observe (W T))) ∧ ZA u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, ZA u (roots.map observe) p bank → Zn u bank (Zl f (observe (W T))) → c.2.1 ≤ p
lemma Zph {u R T c k rest a b o ka kb} (hc : ZbM u R T c) (ho : ZbV u o = true)
    (nd : (Zac rest a b (nb o a b) ka kb).Nodup)
    (h : Zgc u k rest a b (nb o a b) ka kb c = true) :
    Zv u (W T) k (Zac rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold Zgc at h
  cases hr0 : Zaq u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := Zbs dom hP rest 0 s0 hr0
    simp only [Nat.zero_add] at hs0
    set ma := Nat.land a c.1
    set ca := Nat.beq ma 0 || Nat.beq ma c.1
    set mb := Nat.land b c.1
    set cb := Nat.beq mb 0 || Nat.beq mb c.1
    set mz := Nat.land (nb o a b) c.1
    set cz := Nat.beq mz 0 || Nat.beq mz c.1
    have hka : ka = true → (ca || avD u c.1 c.2.2.2 ma) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (ca || avD u c.1 c.2.2.2 ma)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (ka && !(ca || avD u c.1 c.2.2.2 ma)) = false by cases ka; rfl; simp only [Bool.true_and, hka rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hkb : kb = true → (cb || avD u c.1 c.2.2.2 mb) = true := by
      intro hkt; subst hkt; simp only [Bool.true_and] at h
      cases hx : (cb || avD u c.1 c.2.2.2 mb)
      · rw [hx] at h; exact Bool.noConfusion h
      · rfl
    simp only [show (kb && !(cb || avD u c.1 c.2.2.2 mb)) = false by cases kb; rfl; simp only [Bool.true_and, hkb rfl, Bool.not_true], Bool.false_eq_true, ↓reduceIte] at h
    have hsum : s0 + ((bif cz then 1 else 0) + ((bif ka && ca then 1 else 0) + (bif kb && cb then 1 else 0))) =
        (sumc c.1 rest + cn c.1 (nb o a b)) + (ZbF c.1 ka a + ZbF c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = ZbF c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = ZbF c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', ZA u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Zn u bank' (RF f (nb o a b)) ∧
        (∀ v, Zn u bank v → Zn u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (ZbF c.1 ka a + ZbF c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := Zpf o a b ho hr hP (Zbz dom hP ha') (Zbz dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, Zbz dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((Zac rest a b (nb o a b) ka kb).map observe).map (Zl f)) := by
      rw [ZjF]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Zn u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact Zbz dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact Zbz dom r2 (hka rfl)
        · exact kb' v hv
    have bound := Zdx f (ZqX run _ nd rfl) nc r1 supp lo
    rw [ZjF, Zbj] at bound
    have m1 := ZgV dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := ZgV dom kb b (rest.map (RF f))
    have m3 := ZjE dom rest
    have m4 := Zkc dom (nb o a b)
    omega
def ZS (u : Bool) (Z : List ZH) (c : Nat × List (Nat × Nat × Nat)) : ZP :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, Ziw u (Zix s.1 s.2.2.1) c.2)
lemma ZC {u R T} {Z : List ZH} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, Zf u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (ZS u Z), ZbM u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (Zix (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [Zga dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := Zpg q.2 (ZA.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [ZS, Nat.zero_add] using b1, b2, lo⟩
def Zbd (_l : List Nat) (v : Nat) : Nat := v
lemma Zpi : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (Zbd l a) = W (Zbd l b) → W a = W b := by
  intro l hl a b h
  exact h
def ZhR (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
lemma Zkd {u T k} (l : List Nat) (hT : ZhR T l = true) (s : List Nat)
    (h : Zv u (W T) k ((s.map (Zbd l)).map W).toFinset) : Zv u (W T) k (s.map W).toFinset := by
  rw [show (s.map (Zbd l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def Zy (q : KwD) : KwM := q
def Zke (_T : Nat) (_q : KwD) : Bool := false
def Zpj (_l : List Nat) (_q : KwM) : Bool := false
lemma Zra {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : Zke T q = true) (h : Zpj l (Zy q) = true) : Zv false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
lemma Zcp (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
  induction x using Nat.strong_induction_on generalizing y with
  | ind x ih =>
    by_cases hx : x = 0
    · subst hx; simp only [Nat.zero_add, Nat.zero_xor]
    · have h0 : x.testBit 0 = false ∨ y.testBit 0 = false := by
        have hb := congrArg (fun t => t.testBit 0) h
        simp only [Nat.testBit_and, Nat.zero_testBit, Bool.and_eq_false_iff] at hb
        exact hb
      have hxdiv : (x &&& y) / 2 = (x / 2) &&& (y / 2) := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_and]
      have ih' := ih (x / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero hx) (by decide)) (y / 2)
        (by rw [← hxdiv, h])
      have hdiv : (x ^^^ y) / 2 = x / 2 ^^^ y / 2 := by
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_div_two, Nat.testBit_xor]
      have hmod_x : x % 2 = 0 ∨ x % 2 = 1 := Nat.mod_two_eq_zero_or_one x
      have hmod_y : y % 2 = 0 ∨ y % 2 = 1 := Nat.mod_two_eq_zero_or_one y
      have hxm : (x ^^^ y) % 2 = (x + y) % 2 := by
        have hb : (x ^^^ y).testBit 0 = (x + y).testBit 0 := by
          rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero, Nat.add_mod]
          rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [h1, h2]
          · rfl
          · rfl
          · rfl
          · exfalso; rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0; exact absurd h0 (by decide)
        simp only [Nat.testBit_zero, decide_eq_decide] at hb
        have : (x ^^^ y) % 2 < 2 := Nat.mod_lt _ (by decide)
        have : (x + y) % 2 < 2 := Nat.mod_lt _ (by decide)
        omega
      have hc : (x + y) / 2 = x / 2 + y / 2 := by
        rcases hmod_x with h1 | h1 <;> rcases hmod_y with h2 | h2 <;> rw [Nat.testBit_zero, Nat.testBit_zero, h1, h2] at h0
        · omega
        · omega
        · omega
        · exact absurd h0 (by decide)
      have hd1 := Nat.div_add_mod (x ^^^ y) 2
      have hd2 := Nat.div_add_mod (x + y) 2
      omega
lemma Zgd (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := Zcp (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
lemma Zbe {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
lemma ZaJ (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := Zgd b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
lemma ZcY {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
lemma Ziy {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [ZQ, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
lemma ZcZ {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← Ziy hv]
  rw [ZaJ, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
lemma Zba {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
    ∃ idx < K, m.testBit idx = false := by
  by_contra h
  have hm_eq : m = 2 ^ K - 1 := by
    apply Nat.eq_of_testBit_eq; intro idx
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hlt : idx < K
    · simp only [hlt, decide_true]
      cases hb : m.testBit idx
      · exact False.elim (h ⟨idx, hlt, hb⟩)
      · rfl
    · simp only [hlt, decide_false]
      exact Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega)))
  rw [hm_eq, Nat.beq_refl] at hne
  exact Bool.noConfusion hne
def ZU (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (ZU N m) (Nat.pow 2 N))
lemma Zcs (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (ZU N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [ZU, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := Zcs N m x hx
    change x * (1 + ZU N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * ZU N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + ZU N m * x * 2 ^ N < 2 ^ N + ZU N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = ZU N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * ZU N m + 1) * 2 ^ N := by rw [Nat.mul_comm (ZU N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
lemma Zct (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (ZU N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (ZU N (m + 1)) = 2 ^ N * Nat.mul x (ZU N m) + x := by
      change x * (1 + ZU N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (ZU N m)]
      rw [Nat.mul_comm (ZU N m) x, Nat.mul_comm (x * ZU N m) (2 ^ N)]
      rfl
    rw [e, Nat.testBit_two_pow_mul_add _ hx]
    cases i with
    | zero => simp only [Nat.zero_mul, Nat.zero_add, hj, ite_true]
    | succ i' =>
      have hge : ¬ (Nat.succ i' * N + j < N) := by
        have h1 : N ≤ Nat.succ i' * N := Nat.le_mul_of_pos_left N (Nat.succ_pos i')
        omega
      simp only [hge, ↓reduceIte]
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm N j, ← Nat.add_assoc, Nat.add_sub_cancel]
      exact Zct N m x hx i' j (by omega) hj
def Zah (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcr w m then blkM else 0) (Nat.mul (Zah blkM pow2N w ms) pow2N)
lemma Ziz (N w : Nat) : ∀ P : List Nat,
    Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, Zah, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := Ziz N w ps
    simp only [List.map_cons, Zah, List.length_cons, Nat.succ_mul, ZaI]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
lemma ZiA (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, Zah, Zal, ZaI]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
        rw [Nat.testBit_shiftLeft]; simp only [show ¬(j ≥ N) by omega, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit p
      · simp only [Bool.cond_false, Nat.zero_testBit]
      · simp only [Bool.cond_true]
        change (2 ^ N - 1).testBit j = true
        rw [Nat.testBit_two_pow_sub_one]; simp only [hj, decide_true]
    | succ i' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0).testBit (Nat.succ i' * N + j) = false := by
        apply Nat.testBit_eq_false_of_lt
        refine Nat.lt_of_lt_of_le hblk (Nat.pow_le_pow_right (by omega) ?_)
        have := Nat.le_mul_of_pos_left N (Nat.succ_pos i'); omega
      rw [h1, Bool.false_or]
      change (Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact ZiA N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def ZN (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif Zcr w m then 1 else 0) (Nat.mul (ZN w ms) 2)
lemma ZbN (w : Nat) : ∀ Q : List Nat, ZN w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, ZN, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := ZbN w qs
    simp only [List.map_cons, ZN, List.length_cons, Nat.pow_succ, ZaI]
    change ((bif w.testBit q then 1 else 0) ||| (ZN w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
lemma Zda (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (ZN w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, ZN, Zal, ZaI]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (ZN w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (ZN w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show ZN w (qs.map (Nat.pow 2)) * 2 = ZN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
        simp only [Nat.not_le_of_gt Nat.zero_lt_one, decide_false, Bool.false_and]
      rw [h2, Bool.or_false]
      cases w.testBit q <;> rfl
    | succ j' =>
      simp only [List.getElem_cons_succ]
      have h1 : (bif w.testBit q then 1 else 0).testBit (j' + 1) = false := by
        apply Nat.testBit_eq_false_of_lt
        have : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
        exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
      rw [h1, Bool.false_or]
      change (ZN w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show ZN w (qs.map (Nat.pow 2)) * 2 = ZN w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact Zda w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
lemma Zge {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Zv uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := Zba hlt hne
  have hQpos : 0 < Q.length := by
    by_contra hq0
    have he0 : Q.length = 0 := by omega
    rw [he0, Nat.mul_zero] at hidx; omega
  let i := idx / Q.length
  let j := idx % Q.length
  have hi : i < P.length := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx)
  have hj : j < Q.length := Nat.mod_lt idx hQpos
  have eidx : i * Q.length + j = idx := by rw [Nat.mul_comm]; exact Nat.div_add_mod idx Q.length
  have hpi := List.all_eq_true.mp hP P[i] (List.getElem_mem hi)
  have hqj := List.all_eq_true.mp hQ Q[j] (List.getElem_mem hj)
  simp only [Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hpi hqj
  have hw0 : ∀ w ∈ l, if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true :=
    fun w hw => hcov i j hi hj w hw (eidx.symm ▸ htb)
  intro k' _ run
  cases uB
  · obtain ⟨v, hv, hvp, hvq⟩ := Zco run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zw]; exact hpi.2) (by rw [Zw]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [Zw] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := ZaY run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [Zw, Zw, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [Zw, Zw]; exact hw0 x hx
def ZbY : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: ZbY 15 [x] xs
  | n + 1, acc, x :: xs => ZbY n (x :: acc) xs
def Zi (l : List α) : List (List α) := ZbY 16 [] l
lemma Zpk {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ ZbY k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold ZbY at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold ZbY at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold ZbY at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
lemma Zpl {l b : List α} {x : α} (hb : b ∈ Zi l) (hx : x ∈ b) : x ∈ l := by
  rcases Zpk hb hx with h | h
  · cases h
  · exact h
def Zbt (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
lemma Zcu {l : List α} {i : Nat} {x : α} (h : Zbt (Zi l) i = some x) : x ∈ l := by
  unfold Zbt at h
  cases hb : nth (Zi l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact Zpl (Zbw hb) (Zbw h)
abbrev ZK := List ZP × List KwD × List (List Nat) × List Nat × List Nat
def ZK.cuts (t : ZK) : List ZP := t.1
def ZK.kws (t : ZK) : List KwD := t.2.1
def ZK.perms (t : ZK) : List (List Nat) := t.2.2.1
def ZK.mts (t : ZK) : List Nat := t.2.2.2.1
def ZK.xts (t : ZK) : List Nat := t.2.2.2.2
def Zdz (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match Zbt cuts i with
    | some c => Zgc u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match Zbt kwms (Nat.sub i n0) with
      | some q => Zpj (Zab rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), Zbt nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := Zab rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => ZO w s) else kd.all (fun w => ZO (Zbd l w) s))
    | _, _ => false
def ZR : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match ZR ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def Zbu (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if Zdz u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def ZZ (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match Zbu u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match Zbu u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match Zbu u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  Zbu u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def ZaA (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
      else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || ZO z2 s then some hs2
      else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || ZO z3 s then some hs3
    else ZZ true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || ZO z0 s then some hs
      else ZZ false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || ZO z1 s then some hs1
    else ZZ false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def Zdk (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => Zdk u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def Zgf (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match Zdk u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => Zgf u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def Zvv (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := Zah blkM pow2N w PM
  let vw := Nat.mul (ZN w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def Zkf (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(ZO T s)) then none
  else
    let winfo := s.map (Zvv u blkM pow2N repM allM PM QM)
    Zgf u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (ZR winfo) 0 hs
def ZbG (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List ZP)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match Zkf u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => ZbG u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev ZI (u : Bool) (R : List Nat) (T : Nat) (t : ZK) : Prop :=
  (∀ c ∈ t.cuts, ZbM u R T c) ∧ t.kws.all (Zke T) = true ∧ t.perms.all (ZhR T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def ZdA (T : Nat) (t : ZK) : Bool :=
  t.kws.all (Zke T) && t.perms.all (ZhR T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
lemma ZG {u R T t} (hc : ∀ c ∈ t.cuts, ZbM u R T c) (h : ZdA T t = true) : ZI u R T t := by
  simp only [ZdA, Zpa, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
lemma Zkg {u R T t k next o rest a b ja jb i} (ht : ZI u R T t)
    (hn : ∀ s ∈ next, Zv u (W T) k (s.map W).toFinset)
    (ho4 : ZbV u o = true) (nk : (Zac rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : Zdz u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) rest a b (nb o a b) ja jb i = true) :
    Zv u (W T) k (Zac rest a b (nb o a b) ja jb).toFinset := by
  unfold Zdz at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : Zbt (Zi next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ Zab rest a b (nb o a b) ja jb, ZO (Zbd l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (Zbw hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [ZhR, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← ZbW]
          apply Zkd l hsym
          have hsub : (((Zab rest a b (nb o a b) ja jb).map (Zbd l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((Zab rest a b (nb o a b) ja jb).map (Zbd l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (Zbd l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, Zpi l hlt5 he⟩
            exact hgen _ (ZgT nk)
          have hcard : (s.map W).toFinset.card ≤ (((Zab rest a b (nb o a b) ja jb).map (Zbd l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (Zcu hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : Zbt (Zi (t.kws.map Zy)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← ZbW]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (Zcu hg)
          have hqok : Zke T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (Zab rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [Zdw]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact Zra (ZgT nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : Zbt (Zi t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact Zph (ht.1 q (Zcu hg)) ho4 nk hi
def ZaU (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def ZE (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
lemma ZdB (u : Bool) (P Q : List Nat) : ZE u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
lemma ZV {u P Q m1 m2 l1 l2} (h1 : ZE u P Q m1 l1) (h2 : ZE u P Q m2 l2) :
    ZE u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [Zal, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
lemma ZaB {u P Q x} (hx : ZaU u P Q x) : ZE u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
lemma ZsG (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZU Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    ZaU u P Q (w, Zah (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (Zah (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (Zah (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := Zah (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (ZN w (Q.map (Nat.pow 2))) (ZU N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := Ziz N w P
  have hvw : vw < 2 ^ (M * N) := Zcs N M (ZN w (Q.map (Nat.pow 2))) (ZbN w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact ZcY
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := ZiA N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [Zct N M (ZN w (Q.map (Nat.pow 2))) (ZbN w Q) i j hi hj, Zda w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, ZcZ hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, ZQ, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, ZaT, etu, etv']
    simp only [↓reduceIte]
lemma ZgW (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, ZaU u P Q x) →
    ZE u P Q ((ZR ws).headD 0) (ws.map Prod.fst)
  | [], _ => ZdB u P Q
  | x :: xs, hxs => by
    have ih := ZgW u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := ZaB (hxs x (List.mem_cons_self ..))
    unfold ZR
    cases hs : ZR xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [Zal, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact ZV hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using ZV hx ih
lemma ZdC {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    ZE u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
lemma ZdD {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    ZE u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ ZcY
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [ZQ, ZcZ hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [ZaT, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
lemma Zaw (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (Zac rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [Zac, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
lemma ZbZ {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : ZI u R T0 t) (hn : ∀ sx ∈ next, Zv u (W T0) k (sx.map W).toFinset)
    (ho4 : ZbV u o = true) (nk : (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : ZE u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : Zbu u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Zv u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold Zbu at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : Zdz u k t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact Zkg ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact Zge ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
lemma ZiB {u : Bool} {R : List Nat} {T0 : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : ZI u R T0 t) (hn : ∀ sx ∈ next, Zv u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : ZE u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : ZE u t.mts t.xts kaM [a]) (hkb : ZE u t.mts t.xts kbM [b])
    (hkz : ZE u t.mts t.xts kz [nb o a b])
    (hchk : ZZ u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Zv u (W T0) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : ZbV u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [ZbV, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (Zac (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := ZaE jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, ZaE ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases Zay hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases Zay h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ Zab (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases Zkb hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold ZZ at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := Zi t.cuts
  set kwms := Zi (t.kws.map Zy)
  set nx := Zi next
  set m0 := Nat.lor kRest kz
  cases h1 : Zbu u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : Zbu u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : Zbu u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (ZV hkR hkz) (Zaw (prefWs ++ bsWs) a b z false false) hchk
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hkb; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z false true) h3
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) hka; rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true false) h2
        · exact ZbZ ht hn opk nk sub rlen_eq hfit (by have h := ZV (ZV hkR hkz) (ZV hka hkb); rwa [List.append_assoc] at h) (Zaw (prefWs ++ bsWs) a b z true true) h1
lemma Zjm {u : Bool} {R : List Nat} {T : Nat} {t : ZK} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : ZI u R T t) (hn : ∀ sx ∈ next, Zv u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : ZaU u t.mts t.xts (a, ua, va, kaM)) (hb : ZaU u t.mts t.xts (b, ub, vb, kbM))
    (hkR : ZE u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Zv u (W T) k (Zac (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    ZiB ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (ZaB ha) (ZaB hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold ZaA at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else ZZ false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := Zav hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := ZdC (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [ZQ, ZQ, Zal, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [ZQ, ZQ]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := Zav hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := ZdC (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [ZQ, Zal, ZQ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [Zal, Zal]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s then some hs
        else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s then some hs1
          else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s then some hs2
            else ZZ true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || ZO (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := ZdD (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [ZQ, ZQ]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || ZO (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := ZdD (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [Zal, Zal]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || ZO (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := ZdD (u := true) (z := nb 2 a b) (@Zbe ua ub _ ha.1) (@Zbe va vb _ ha.2.1) (fun i j hi hj => by
              rw [ZaJ, ZaJ, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [ZaT, ZQ, ZaT, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := Zav hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || ZO (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := ZdD (u := true) (z := nb 3 a b) (@Zbe ub ua _ hb.1) (@Zbe vb va _ hb.2.1) (fun i j hi hj => by
              rw [ZaJ, ZaJ, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [ZaT, ZQ, ZaT, ZQ]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
lemma ZjG {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaU u P Q x) → ZE u P Q prefK prefWs →
    Zdk u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (ZR ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      ZE u P Q kRest (pW ++ bW) ∧
      ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaU u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, ZaU u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := ZgW u P Q tl htl
      unfold Zdk at hgo
      cases hst : ZR tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZR l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZR; cases ZR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZR; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : ZE u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := ZV hkP hsf_cov
        cases hpk_eq : ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : ZE u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : Zdk u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (ZR tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
lemma ZsH {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List ZP)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, ZaU u P Q x) → ZE u P Q prefK prefWs →
    Zgf u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (ZR ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZE u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        ZE u P Q kRest (pW ++ bW) ∧
        ZaA u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : ZaU u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, ZaU u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold Zgf at hgo
      cases hst : ZR tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), ZR l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold ZR; cases ZR tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : ZR (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold ZR; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : Zdk u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : Zdk u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (ZR tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZjG tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ZjG tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : ZE u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := ZV (ZaB hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : Zgf u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (ZR tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
lemma Zvw {u R T E t k next s hs hs_out} (hB : Zz T R E = true) (ht : ZI u R T t)
    (hn : ∀ sx ∈ next, Zv u (W T) k (sx.map W).toFinset)
    (h : Zkf u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) s hs = some hs_out) :
    Zv u (W T) (k + 1) (s.map W).toFinset := by
  have b := ZbE hB
  unfold Zkf at h
  dsimp only at h
  cases hpre : asc s && !(ZO T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := ZgU ha
    have lt := (Zis ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := ZcG (lt x hx) b.1 e; subst this
      have : ZO x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (Zvv u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (ZU t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, ZaU u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact ZsG u t.mts t.xts (lt w hw)
    apply Zpc ndW hTm
    intro a' ha' b' hb' d hd ka kb hab fresh hprop hlen
    obtain ⟨a, ham, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨c, hcm, rfl⟩ := List.mem_map.mp hb'
    have hac : a ≠ c := fun h => hab (by rw [h])
    have ha_ex : ∃ xa ∈ winfo, xa.1 = a := by
      rw [← hfst] at ham
      obtain ⟨xa, hxa, e⟩ := List.mem_map.mp ham
      exact ⟨xa, hxa, e⟩
    have hc_ex : ∃ xc ∈ winfo, xc.1 = c := by
      rw [← hfst] at hcm
      obtain ⟨xc, hxc, e⟩ := List.mem_map.mp hcm
      exact ⟨xc, hxc, e⟩
    obtain ⟨xa, hxa, exa⟩ := ha_ex
    obtain ⟨xc, hxc, exc⟩ := hc_ex
    have hne_xc : xa.1 ≠ xc.1 := by rw [exa, exc]; exact hac
    have allM_eq : Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 = 2 ^ (t.mts.length * t.xts.length) - 1 := rfl
    have hgo' : Zgf u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
        s [] winfo s (ZR winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := ZsH winfo s [] 0 hs hs_out hfst.symm hwinfo (ZdB u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        ZaU u t.mts t.xts (p1, u1, v1, k1) → ZaU u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        ZE u t.mts t.xts kRest (pW ++ bW) →
        ZaA u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Zv u (W T) k (Zac (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact Zjm ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold Zaj at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (ZfZ d a c) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold Zaj Zac; rw [ZfZ]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold Zaj at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := ZoT hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [ZfZ]; exact (Zin hd _ _).symm) fits
      have e : (Zaj (s.map W) (W a) (W c) d ka kb).toFinset = (Zac (pW ++ bW) c a (nb (ZbP d) c a) kb ka).toFinset := by
        unfold Zaj Zac; rw [ZfZ, Zin hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
lemma Zcv {u R T E t k next} (hB : Zz T R E = true) (ht : ZI u R T t)
    (hn : ∀ sx ∈ next, Zv u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    ZbG u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) Ws hs = true →
    Zr u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold ZbG at hl
    cases h1 : Zkf u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (ZU t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (Zi t.cuts) (Zi (t.kws.map Zy)) t.perms (Zi next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact Zvw hB ht hn h1
      · exact Zcv hB ht hn ss hs' hl st hst
def Zpm (t : ZK) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (ZU t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def ZM (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : ZK)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List ZP)) (kwms : List (List KwM)) : Prop :=
  Zz T R E = true ∧ ZI u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = ZU t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = Zi t.cuts ∧ kwms = Zi (t.kws.map Zy)
lemma ZD {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : Zz T R E = true) (ht : ZI u R T t)
    (hc : Zpm t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    ZM u R T E t n0 n1 blkM M N pow2N repM allM PM QM (Zi t.cuts) (Zi (t.kws.map Zy)) := by
  simp only [Zpm, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
lemma Zm {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : ZM u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : Zr u T k next) (hnl : nl = next.length) (hnx : nx = Zi next)
    (h : ZbG u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    Zr u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact Zcv hB ht hI Wpart hs h
def ZdE (cs : List (List Nat)) (i : Nat) : Nat :=
  match Zbt cs i with | some v => v | none => 0
def ZiC : List Nat → List Nat
  | [] => []
  | w :: ws =>
    let w1 := Nat.div w 16; let w2 := Nat.div w1 16; let w3 := Nat.div w2 16
    let w4 := Nat.div w3 16; let w5 := Nat.div w4 16; let w6 := Nat.div w5 16
    let w7 := Nat.div w6 16; let w8 := Nat.div w7 16; let w9 := Nat.div w8 16
    let w10 := Nat.div w9 16; let w11 := Nat.div w10 16; let w12 := Nat.div w11 16
    let w13 := Nat.div w12 16; let w14 := Nat.div w13 16; let w15 := Nat.div w14 16
    Nat.mod w 16 :: Nat.mod w1 16 :: Nat.mod w2 16 :: Nat.mod w3 16 ::
    Nat.mod w4 16 :: Nat.mod w5 16 :: Nat.mod w6 16 :: Nat.mod w7 16 ::
    Nat.mod w8 16 :: Nat.mod w9 16 :: Nat.mod w10 16 :: Nat.mod w11 16 ::
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: ZiC ws
def Zgg (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => Zgg v n (v :: acc)
def Zbv (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := ZdE pal b
      Zbv pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := ZdE pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        Zbv pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            Zbv pal prev n rest2 (Zgg prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else Zbv pal prev n rest (Zgg prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := ZdE pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            Zbv pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            Zbv pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            Zbv pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            Zbv pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def Zb (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  Zbv pal 0 tokens (ZiC ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def ZW : List Sig := Zag [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (ZW.getD i.val zero)
lemma ZsI : List.ofFn (fun i : Fin 6 => ZW.getD i.val zero) = ZW := rfl
lemma sampled (r : Row) : List.ofFn (sample r) = ZW.map (bit r) := by rw [← ZsI, List.map_ofFn]; rfl
lemma Zpn : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
  intro p
  unfold PEqualNP.MetaComplexity.tableIndex
  rw [Fin.sum_univ_six]
  change (if p.val.testBit 0 = true then 2 ^ 0 else 0) + (if p.val.testBit 1 = true then 2 ^ 1 else 0) +
    (if p.val.testBit 2 = true then 2 ^ 2 else 0) + (if p.val.testBit 3 = true then 2 ^ 3 else 0) +
    (if p.val.testBit 4 = true then 2 ^ 4 else 0) + (if p.val.testBit 5 = true then 2 ^ 5 else 0) = p.val
  have hp := p.isLt
  have hb : ∀ (k : Nat), (if p.val.testBit k = true then 2 ^ k else 0) = (p.val / 2 ^ k % 2) * 2 ^ k := by
    intro k; rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
    rcases Nat.mod_two_eq_zero_or_one (p.val / 2 ^ k) with h | h <;> rw [h] <;> simp
  simp only [hb]
  omega
lemma ZgX (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (Zw r (xN 0)).trans (Zbq 0 r)
  | ⟨1, _⟩ => exact (Zw r (xN 1)).trans (Zbq 1 r)
  | ⟨2, _⟩ => exact (Zw r (xN 2)).trans (Zbq 2 r)
  | ⟨3, _⟩ => exact (Zw r (xN 3)).trans (Zbq 3 r)
  | ⟨4, _⟩ => exact (Zw r (xN 4)).trans (Zbq 4 r)
  | ⟨5, _⟩ => exact (Zw r (xN 5)).trans (Zbq 5 r)
lemma Zpo (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (ZgX r)
  rw [he]; exact Zpn r
lemma ZiD (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [Zw]; simp only [fOf, Zpo]
lemma ZjH (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates ZW).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← ZoY, Ziq _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def ZhS (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
lemma ZiE (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (ZhS b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [ZgX]
  change (((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64).testBit i.val = _
  set a0 := bif b0 then 1 else 0
  set a1 := bif b1 then 1 else 0
  set a2 := bif b2 then 1 else 0
  set a3 := bif b3 then 1 else 0
  set a4 := bif b4 then 1 else 0
  set a5 := bif b5 then 1 else 0
  have h1 : (bif b1 then 2 else 0) = 2 * a1 := by cases b1 <;> rfl
  have h2 : (bif b2 then 4 else 0) = 4 * a2 := by cases b2 <;> rfl
  have h3 : (bif b3 then 8 else 0) = 8 * a3 := by cases b3 <;> rfl
  have h4 : (bif b4 then 16 else 0) = 16 * a4 := by cases b4 <;> rfl
  have h5 : (bif b5 then 32 else 0) = 32 * a5 := by cases b5 <;> rfl
  have c0 : a0 ≤ 1 := by cases b0 <;> decide
  have c1 : a1 ≤ 1 := by cases b1 <;> decide
  have c2 : a2 ≤ 1 := by cases b2 <;> decide
  have c3 : a3 ≤ 1 := by cases b3 <;> decide
  have c4 : a4 ≤ 1 := by cases b4 <;> decide
  have c5 : a5 ≤ 1 := by cases b5 <;> decide
  rw [h1, h2, h3, h4, h5, Nat.mod_eq_of_lt (by omega), Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  match i with
  | ⟨0, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 != 0) = b0; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 1 % 2 = a0 by omega]; cases b0 <;> rfl
  | ⟨1, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 != 0) = b1; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 2 % 2 = a1 by omega]; cases b1 <;> rfl
  | ⟨2, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 != 0) = b2; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 4 % 2 = a2 by omega]; cases b2 <;> rfl
  | ⟨3, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 != 0) = b3; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 8 % 2 = a3 by omega]; cases b3 <;> rfl
  | ⟨4, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 != 0) = b4; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 16 % 2 = a4 by omega]; cases b4 <;> rfl
  | ⟨5, _⟩ => change ((a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 != 0) = b5; rw [show (a0 + 2 * a1 + 4 * a2 + 8 * a3 + 16 * a4 + 32 * a5) / 32 % 2 = a5 by omega]; cases b5 <;> rfl
lemma Zjn (x : Fin 6 → Bool) :
    sample (ZhS (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [ZiE]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
lemma Zjo {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates ZW).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates ZW).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← Zjn x]
  change (C.wires (List.ofFn (sample (ZhS (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← ZjH C h C.output (ZhS (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', ZiD]
lemma Zpp (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
lemma ZaF (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
    (a b : List Bool) (hlen : a.length = b.length) (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    ∀ i, (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).getD i false = true →
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) b).getD i false = true := by
  induction gs generalizing a b with
  | nil => exact fun i hi => hle i hi
  | cons g gs ih =>
    intro i hi
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem g hg')) _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, hlen]) ?_ i hi
    intro j hj
    by_cases hlt : j < a.length
    · have hltb : j < b.length := hlen ▸ hlt
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hj
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
      rw [← List.getD_eq_getElem _ _ hlt] at hj
      exact hle j hj
    · have heq : j = a.length := by by_contra hne; rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hj; exact Bool.false_ne_true hj
      subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hj
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hj ⊢
      exact Zpp g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma Zbb (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, ZF g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [ZF, h, Bool.true_eq_false] at this
private lemma ZdF (gs : List Gate) (h : gs.countP ZF = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ ZF g = true ∧
      (∀ x ∈ pre, ZF x = false) ∧ (∀ x ∈ post, ZF x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : ZF g
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨pre, g', post, eq, hg', hp, hq⟩ := ih h
      refine ⟨g :: pre, g', post, by rw [eq]; rfl, hg', ?_, hq⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hp x hx
    · simp only [hg, ↓reduceIte] at h
      refine ⟨[], g, gs, rfl, hg, fun _ h' => False.elim (List.not_mem_nil h'), ?_⟩
      intro x hx
      have hz0 : gs.countP ZF = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : ZF x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma ZbH (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma ZbI (p q : Nat) (hle : p &&& q = p) :
    ∀ i, (List.ofFn fun j : Fin 6 => p.testBit j).getD i false = true →
      (List.ofFn fun j : Fin 6 => q.testBit j).getD i false = true := by
  intro i hi
  have hi6 : i < 6 := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by simp only [List.length_ofFn]; omega)] at hi
    exact Bool.false_ne_true hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn] at hi
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_ofFn, hi6]), List.getElem_ofFn]
  have he : (p &&& q).testBit i = p.testBit i := congrArg (fun z => z.testBit i) hle
  rw [Nat.testBit_and, hi, Bool.true_and] at he
  exact he
private lemma ZdG {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) (hveq : va = vb) :
    ∀ i, (wa ++ [va]).getD i false = true → (wb ++ [vb]).getD i false = true := by
  intro i hi
  by_cases hlt : i < wa.length
  · have hltb : i < wb.length := hlen ▸ hlt
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hlt] at hi
    rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega), List.getElem_append_left hltb, ← List.getD_eq_getElem _ _ hltb]
    exact hle i (by rwa [List.getD_eq_getElem _ _ hlt])
  · by_cases heq : i = wa.length
    · subst heq
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)] at hi
      rw [hlen, List.getD_eq_getElem _ _ (by simp only [List.length_append, List.length_cons, List.length_nil, Nat.lt_add_one]), List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero] at hi ⊢
      exact hveq ▸ hi
    · rw [List.getD_eq_default _ _ (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)] at hi
      exact Bool.noConfusion hi
private lemma Zbp (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
    (hle : ∀ i, wa.getD i false = true → wb.getD i false = true) :
    g.op.eval (g.inputs.map fun j => wb.getD j false) = true →
      g.op.eval (g.inputs.map fun j => wa.getD j false) = true := by
  intro hv
  rw [hg] at hv ⊢
  cases hin : g.inputs with
  | nil => simp only [List.map_nil, List.headD_nil, GateOp.eval]; decide
  | cons idx _ =>
    simp only [hin, List.map_cons, List.headD_cons, GateOp.eval, Bool.not_eq_true'] at hv ⊢
    by_contra hwt
    have hwa : wa.getD idx false = true := by cases hq : wa.getD idx false; exact absurd hq hwt; rfl
    rw [hle idx hwa] at hv
    exact Bool.noConfusion hv
private lemma ZiF (gs : List Gate) :
    gs.countP ZF + gs.countP (fun q => !ZF q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases ZF g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def Zkh (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)
def ZB (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ ZB T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        ZB T n k (m - 1) (insert (neg a) U))
lemma ZB.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, ZB T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
lemma ZB.stop' {T : Sig} (n k m : Nat) (hp : proper T) : ZB T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
lemma ZB.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : ZB T n k m (insert (bin d a b) U)) :
    ZB T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZB.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : ZB T n k m (insert (neg a) U)) : ZB T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
lemma ZB.mono {T : Sig} : ∀ {n k m S}, ZB T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → ZB T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
lemma ZB.proper_mem {T : Sig} {n k m S} (h : ZB T n k m S) : ∀ x ∈ S, proper x := by
  refine ZB.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
  · intro _ _ hp x hx; rw [Finset.mem_singleton.mp hx]; exact hp
  · intro k m U a b d _ _ ha hb _ _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact hb
    · exact ih x (Finset.mem_insert_of_mem hx)
  · intro k m U a _ ha _ ih x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha
    · exact ih x (Finset.mem_insert_of_mem hx)
lemma ZB.size {T : Sig} {n k m S} (h : ZB T n k m S) : S.card ≤ k + 1 := by
  refine ZB.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
  · intro _ _ _; simp only [Finset.card_singleton]; omega
  · intro k m U a b d _ hk _ _ _ hf ih
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
  · intro k m U a _ _ hf ih
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := U)
    omega
lemma ZB.diff {T : Sig} {n k m S} (h : ZB T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine ZB.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [Zau, Zau, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [Zai, Zai, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
lemma ZcH {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [Zau] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
lemma ZB.markov {T : Sig} {n k m S} (h : ZB T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine ZB.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (ZcH hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (ZcH hd h12) (ZcH hd h23) (ZcH hd h34)⟩
  · intro k m U a hm0 _ _ ih
    refine ⟨fun hm => absurd hm (by omega), fun hm r1 r2 r3 r4 h12 h23 h34 t1 t2 t3 t4 => ?_⟩
    have m1 : m - 1 = 0 := by omega
    have mono := ih.1 m1
    have sub : ∀ {r s}, LeS (insert a U) r s → ∀ e ∈ U, bit r e = true → bit s e = true :=
      fun hl e he => hl e (Finset.mem_insert_of_mem he)
    have ha := fun {r s : Row} (hl : LeS (insert a U) r s) => hl a (Finset.mem_insert_self _ _)
    cases e2 : bit r2 a
    · have e1 : bit r1 a = false := by
        cases e1 : bit r1 a
        · rfl
        · have := ha h12 e1; rw [e2] at this; exact Bool.noConfusion this
      have l : LeS (insert (neg a) U) r1 r2 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zai, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [Zai, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this
noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (Zl f (observe s))
lemma ZaV (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (Zl f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
lemma Zcw (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (Zl f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
lemma Zat (f : Row → Row) (a : Sig) :
    Zl f (observe (neg a)) = inv (Zl f (observe a)) := by
  rw [ZjC]; rfl
lemma ZB.contract {T : Sig} {n k m S} (h : ZB T n k m S) (f : Row → Row)
    (nc : ¬Zu (Zl f (observe T))) :
    ∀ {roots : List (Zs Row)} {p bank}, ZA true roots p bank →
      (∀ s ∈ S, Zn true bank (Zl f (observe s))) →
      ∃ q next, ZA true roots q next ∧ Zn true next (Zl f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine ZB.ind (motive := fun k _ S => ∀ {roots : List (Zs Row)} {p bank}, ZA true roots p bank →
      (∀ s ∈ S, Zn true bank (Zl f (observe s))) →
      ∃ q next, ZA true roots q next ∧ Zn true next (Zl f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := ZcX roots d (Or.inl hd) hp ha hb
    rw [← Zbo, ← ZfX] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Zn true n1 (Zl f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Zcw f hu] at le2
    have m1 := ZaV f a (insert b U)
    have m2 := ZaV f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Zn true bank (Zl f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [Zat]; exact ZaQ rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Zcw f hu, Zat, Zdi] at le2
    have m1 := ZaV f a U
    exact ⟨q, nx, r2, hT, by omega⟩
def ZaK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
lemma ZdH {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply Zap; intro r; rw [Zai, Zw, Zw, ZaT]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
lemma ZcI {T Tp : Nat} (h : ZaK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [ZaK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, ZdH])
lemma ZgY {T Tp : Nat} (h : ZaK T Tp = true) (f : Row → Row) {bank : List (Zs Row)}
    (ha : Zn true bank (Zl f (observe (W T)))) : Zn true bank (Zl f (observe (W Tp))) := by
  rcases ZcI h with e | e
  · rwa [← e]
  · rw [e, Zat] at ha
    have := ZaQ rfl ha; rwa [ZaN] at this
lemma Zvx {T Tp : Nat} (h : ZaK T Tp = true) (f : Row → Row)
    (nc : ¬Zu (Zl f (observe (W Tp)))) : ¬Zu (Zl f (observe (W T))) := by
  rcases ZcI h with e | e
  · rwa [e]
  · rw [e, Zat]; intro hc; exact nc (ZaN (Zl f (observe (W Tp))) ▸ Zax hc)
def ZbA (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match Zaq true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zki (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
lemma Zrb {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : ZP} (hc : ZbM true R Tp c) (hr : ZaK T Tp = true)
    (nd : (l.map W).Nodup) (h : ZbA k l c = true) : ∀ n m, ¬ZB (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold ZbA at h
  cases hr0 : Zaq true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := Zbs dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Zn true bank (Zl f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (Zvx hr f nc) hreach hs
    have hb := lo q nx r2 (ZgY hr f hT)
    rw [Zki f nd] at le2
    have := ZjE dom l
    omega
def tbP (w r : Nat) : Bool := Zcr w (Nat.pow 2 r)
lemma Zpq (w r : Nat) : tbP w r = w.testBit r := ZaI w r
def ZcJ (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma ZiG {T k m p q : Nat} {l : List Nat} (h : ZcJ T m p q l = true) :
    ∀ n, ¬ZB (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZcJ, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, Zpq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (Zw r T).trans tp
  have ts : bit s (W T) = false := (Zw s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [Zw, Zw]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [Zw] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def ZbQ (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
lemma ZgZ {T k m c : Nat} {l : List Nat} (h : ZbQ T m c l = true) :
    ∀ n, ¬ZB (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [ZbQ, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, Zpq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [Zw] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((Zw _ _).trans t1) ((Zw _ _).trans t2) ((Zw _ _).trans t3) ((Zw _ _).trans t4)
def Zkj (T p q : Nat) : Bool := Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q)
def ZhT (m p q : Nat) (l : List Nat) : Bool :=
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
lemma Zrc {T m p q : Nat} {l : List Nat} (h1 : Zkj T p q = true) (h2 : ZhT m p q l = true) :
    ZcJ T m p q l = true := by
  unfold ZcJ; unfold Zkj at h1; unfold ZhT at h2; rw [h1, h2]; rfl
def ZiH (T c : Nat) : Bool :=
  tbP T (c % 64) && !(tbP T (c / 64 % 64)) && tbP T (c / 4096 % 64) && !(tbP T (c / 262144 % 64))
def ZdI (m c : Nat) (l : List Nat) : Bool :=
  Nat.ble m 1 && l.all (fun e => (!(tbP e (c % 64)) || tbP e (c / 64 % 64)) && (!(tbP e (c / 64 % 64)) || tbP e (c / 4096 % 64)) &&
    (!(tbP e (c / 4096 % 64)) || tbP e (c / 262144 % 64)))
lemma Zpr {T m c : Nat} {l : List Nat} (h1 : ZiH T c = true) (h2 : ZdI m c l = true) :
    ZbQ T m c l = true := by
  unfold ZiH at h1; unfold ZdI at h2; unfold ZbQ
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨a1, a2⟩, a3⟩, a4⟩ := h1
  obtain ⟨b1, b2⟩ := h2
  exact ⟨⟨⟨⟨⟨b1, a1⟩, a2⟩, a3⟩, a4⟩, b2⟩
def ZaW (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: ZaW w xs
def ZcK (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || ZO z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def ZcL (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif ZO z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def Zbl (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then ZcK s k m a b (ZaW b (ZaW a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => ZcL s k m a (ZaW a s)) else [])
abbrev Zh := List Nat × Nat × Nat
def Zbc (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => ZbA k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => ZO x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then ZcJ T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => ZbQ T m c kid
  | none => false
def ZcM (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then ZhT m (c / 64) (c % 64) kid else ZdI m (c - 4096) kid)
def ZcN (T : Nat) (CP : List Nat) : Bool :=
  CP.all (fun c => bif Nat.blt c 4096 then Zkj T (c / 64) (c % 64) else ZiH T (c - 4096))
def Zar (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || ZcM T CP kid m then Zar T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif Zbc T cuts D CH kid k m h then Zar T cuts D CH CP ks hs' else none
def Zca (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(ZO T e.1) then Zar T cuts D CH CP (Zbl e.1 e.2.1 e.2.2) hs else none
def ZcE (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) : List Zh → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match Zca T cuts D CH CP e hs with
    | none => false
    | some hs' => ZcE T cuts D CH CP es hs'
def Zsc (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else ZdE WS (c % B - 1) :: Zsc WS B f (c / B)
def Zk (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List Zh :=
  cs.map (fun c => (Zsc WS B 16 (c / 4), t - c % 4, c % 4))
def unW (n : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => n % 18446744073709551616 :: unW (n / 18446744073709551616) f
def unB (b x : Nat) : Nat → List Nat
  | 0 => []
  | f + 1 => x % 2 ^ b :: unB b (x / 2 ^ b) f
def Zj (nc nD : Nat) : Nat → List Nat → List Nat
  | _, [] => []
  | p, h :: hs =>
    bif Nat.ble 1048576 h then (nc + (p + (h - 1048576) - 128)) :: Zj nc nD (p + (h - 1048576) - 128) hs
    else h :: Zj nc nD (bif Nat.ble nc h && Nat.blt h (nc + nD) then h - nc else p) hs
def Zsd (T : Nat) (e : Zh) : Prop := ∀ n, ¬ZB (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def Zc (T : Nat) (D : List Zh) : Prop := ∀ e ∈ D, Zsd T e
lemma ZdJ (T : Nat) : Zc T [] := fun _ h => by cases h
lemma Za {T D1 D2} (h1 : Zc T D1) (h2 : Zc T D2) : Zc T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
lemma ZbB {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    Zar T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || ZcM T CP x.1 x.2.2) = true ∨
      ∃ h, Zbc T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold Zar at hc
    cases he : (Nat.blt (k + 1) kid.length || ZcM T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : Zbc T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact ZbB ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact ZbB ks hs r hc x hx
lemma Zrd {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbM true R Tp x) (hD : Zc T D) (hH : ZcN T CP = true)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || ZcM T CP kid m) = true ∨ ∃ h, Zbc T cuts D CH kid k m h = true) :
    ∀ n, ¬ZB (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, hcm, hc⟩ := List.any_eq_true.mp h
      have hh := List.all_eq_true.mp hH c hcm
      cases hb : Nat.blt c 4096
      · rw [hb] at hc hh; exact ZgZ (Zpr hh hc) n run
      · rw [hb] at hc hh; exact ZiG (Zrc hh hc) n run
  unfold Zbc at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact ZgZ h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact ZiG h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (Zbw hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [ZO, List.any_eq_true] at this
          obtain ⟨y', hy', e'⟩ := this
          rw [← Nat.eq_of_beq_eq_true e']
          exact List.mem_toFinset.mpr (List.mem_map_of_mem hy')
        have eq : (kid.map W).toFinset = (e.1.map W).toFinset := by
          apply Finset.eq_of_subset_of_card_le sub
          rw [List.toFinset_card_of_nodup nd, List.length_map, ← Nat.eq_of_beq_eq_true hl]
          exact (List.toFinset_card_le _).trans (by rw [List.length_map])
        exact de n (eq ▸ run.mono hk hm)
  · rw [hb] at h; simp only [Bool.cond_true] at h
    cases hn : nth cuts hh with
    | none => rw [hn] at h; exact Bool.noConfusion h
    | some c =>
      rw [hn] at h
      exact Zrb (hcuts c (Zbw hn)) hraw nd h n m run
lemma Zcb {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (ZaW w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := Zcb hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [ZaW, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (ZcG (h x (List.mem_cons_self ..)) hw h')
      simp only [ZaW, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
lemma ZiI (w : Nat) : ∀ (l : List Nat), ∀ x ∈ ZaW w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold ZaW at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ZiI w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
lemma Zps {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
lemma ZjI {z : Nat} {s : List Nat} (h : z ∈ s) : ZO z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
lemma Zre (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
lemma ZiJ {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : ZO z s = false := by
  cases hm1 : ZO z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)
lemma Zkk {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbM true R Tp x) (hD : Zc T D) (hH : ZcN T CP = true)
    {e : Zh} {hs r : List Nat} (h : Zca T cuts D CH CP e hs = some r) : Zsd T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold Zca at h
  cases hst : (asc s && !(ZO T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := ZgU hasc
  have s64 := (Zis hasc).2
  have allk := ZbB _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ Zbl s k m, (x.1.map W).Nodup → ∀ n, ¬ZB (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => Zrd hraw hcuts hD hH nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcG (s64 a ha) hT ea] at ha
    rw [ZjI ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [ZcG (s64 a ha) hT ea] at ha
    rw [ZjI ha] at hTs; exact Bool.noConfusion hTs
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    obtain ⟨b, hb, rfl⟩ := memS (hS ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have hab : a ≠ b := fun e => hAB (by rw [e])
    have zp := tail.proper_mem _ (Finset.mem_insert_self _ _)
    have key : ∀ x y : Nat, x ∈ s → y ∈ s → x < y → (W x = W a ∧ W y = W b ∨ W x = W b ∧ W y = W a) → False := by
      intro x y hx hy hxy hcase
      have Seq : (s.map W).toFinset = insert (W x) (insert (W y) U) := by
        rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]; exact hS
        · rw [ex, ey, hS, Finset.insert_comm]
      have Zeq : bin d (W a) (W b) = W (nb d x y) := by
        rw [ZfZ]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, Zps hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := ZaW y (ZaW x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := Zcb (s64 x hx) s s64'
        have h2 := Zcb (s64 y hy) (ZaW x s) (fun t ht => s64 t (ZiI _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ Zbl s k m := by
        unfold Zbl
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold ZcK
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || ZO (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, Zpb])⟩, ZiJ hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, ZbU, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [Zbk (swnd.erase _), Zbk swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (ZcG (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, ZaO, ZaO, restS, Zeq]
        congr 1
        exact ZaH (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, ZaE ka _ _ (ZaE kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases Zay hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases Zay hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases Zay hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := ZdH.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := ZaW a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := Zcb (s64 a ha) s s64'
    have kmem : kid ∈ Zbl s k m := by
      unfold Zbl
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold ZcL
      dsimp only; rw [ZiJ hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, ZbU, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, ZaO, Zbk swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact Zre (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, ZaE ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases Zay hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
lemma ZiK {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbM true R Tp x) (hD : Zc T D) (hH : ZcN T CP = true) :
    ∀ (D' : List Zh) (hs : List Nat), ZcE T cuts D CH CP D' hs = true → Zc T D'
  | [], _, _ => ZdJ T
  | e :: es, hs, h => by
    unfold ZcE at h
    cases hst : Zca T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Zkk hT hraw hcuts hD hH hst
      · exact ZiK hT hraw hcuts hD hH es hs' h x hx
lemma Zdb {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
lemma Zkl (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (ZF g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (ZF g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : ZF g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => ZbD a)
    have r := ZqW false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold ZaG represented at r; rw [ZbD] at r
      exact absurd hp (r.resolve_left hn)
    · rw [ZbD] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [ZF] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := ZbT hp
      exact ⟨w.getD i zero, Zdb rfl pa.1, pa, rfl⟩
lemma Zrf {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, ZB T n (gs.countP (fun g => !ZF g)) (gs.countP ZF) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, ZB.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !ZF g) = gs.countP (fun g => !ZF g) + (if ZF g then 0 else 1) := by
      rw [List.countP_cons]; try (cases ZF g <;> simp)
    have c2 : (g :: gs).countP ZF = gs.countP ZF + (if ZF g then 1 else 0) := by
      rw [List.countP_cons]; try (cases ZF g <;> simp)
    rw [c1, c2]
    set z := gv w g
    by_cases hz : z ∈ S ∧ z ∉ w
    · obtain ⟨hzS, hzw⟩ := hz
      have zp := run.proper_mem z hzS
      have hU : ∀ a ∈ S.erase z, a ∈ w := by
        intro a ha
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp ha
        exact (List.mem_append.mp (sub a hm)).resolve_right (fun h => hne (List.mem_singleton.mp h))
      have hSz : insert z (S.erase z) = S := Finset.insert_erase hzS
      rcases Zkl w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply ZB.two' hd pa pb hab
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact hb)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact hb
          · exact hU v hv
      · rw [hg]; simp only [ite_true, Nat.add_zero]
        refine ⟨n + 1, insert a (S.erase z), ?_, ?_⟩
        · apply ZB.one' pa
          · intro hm; rw [← eq] at hm
            rcases Finset.mem_insert.mp hm with e | hm
            · exact hzw (by rw [show z = gv w g from rfl, e]; exact ha)
            · exact (Finset.notMem_erase z S) hm
          · rw [← eq, hSz]; exact run
        · intro v hv
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact ha
          · exact hU v hv
    · refine ⟨n, S, run.mono (by split <;> omega) (by split <;> omega), ?_⟩
      intro a ha
      rcases List.mem_append.mp (sub a ha) with h | h
      · exact h
      · have := List.mem_singleton.mp h; subst this
        by_contra hw; exact hz ⟨ha, hw⟩
lemma Zjp {T p0 p1 p2 p3 : Nat} (hnm : Zkh T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP ZF := by
  classical
  simp only [Zkh, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP ZF := by
    by_contra hlt2
    have hle1 : C.gates.countP ZF ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := Zpn ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP ZF) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, ZF g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        ZaF C.gates (Zbb C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (ZbI p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP ZF = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := ZdF C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [ZF, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        ZaF pre (Zbb pre lgpre hpre) (x p0) (x p1) rfl (ZbI p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        ZaF pre (Zbb pre lgpre hpre) (x p1) (x p2) rfl (ZbI p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        ZaF pre (Zbb pre lgpre hpre) (x p2) (x p3) rfl (ZbI p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [ZbH, ZbH]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [ZbH, ZbH]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := Zbp g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := Zbp g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := ZdG l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply ZaF post (Zbb post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := Zbp g hgop hpre01 hv1
        have hstep01 := ZdG l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply ZaF post (Zbb post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
lemma Zdu {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : ZaK T Tp = true) (hnm : Zkh T p0 p1 p2 p3 = true)
    (hB : Zz Tp [0, 1, 2, 3, 4, 5] E = true) (hf : ZY true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : Zc T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := Zjp hnm C legal correct
  have hsum := ZiF C.gates
  have b := ZbE hB
  have hT64 : T < 2 ^ 64 := by simp only [ZaK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases ZcI hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply ZbT; rw [Zio]; exact b.2.2.2.2.2
  have goalEq : (execute C.gates ZW).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (ZjH C legal C.output r).trans ((correct (sample r)).trans (ZiD T r).symm)
  obtain ⟨n, S, run, sub⟩ := Zrf C.gates ZW legal pT (Zdb goalEq pT.1)
  have eqS : S = ZW.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases ZcI hraw with e | e
        · rwa [e]
        · rw [e, Zai, Zai]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP ZF
  · have nc : ¬Zu (Zl id (observe (W T))) := ZaZ pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (ZA.start (u := true) (roots := ZW.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (ZgY hraw id hT)
    omega
  · have m2 : C.gates.countP ZF = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = ZW.toFinset := by
      simp only [ZW, Zag, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
noncomputable def Zgh (p : Nat → Bool) (l : List Nat) : Bool := List.rec true (fun h _ r => p h && r) l
lemma ZcO (p : Nat → Bool) : ∀ l, Zgh p l = l.all p
  | [] => rfl
  | h :: t => by show (p h && Zgh p t) = _; rw [ZcO p t]; rfl
noncomputable def Zdl (z : Nat) (l : List Nat) : Bool := List.rec false (fun x _ r => Nat.beq x z || r) l
lemma ZbR (z : Nat) : ∀ l, Zdl z l = ZO z l
  | [] => rfl
  | h :: t => by show (Nat.beq h z || Zdl z t) = _; rw [ZbR z t]; unfold ZO; rfl
noncomputable def ZbO {α : Type} (l : List α) : Nat := List.rec 0 (fun _ _ r => r + 1) l
lemma ZcP {α : Type} : ∀ l : List α, ZbO l = l.length
  | [] => rfl
  | _ :: t => by show ZbO t + 1 = _; rw [ZcP t]; rfl
noncomputable def ZiL {α : Type} (l : List α) : Nat → Option α :=
  List.rec (motive := fun _ => Nat → Option α) (fun _ => none) (fun x _ r n => bif Nat.beq n 0 then some x else r (n - 1)) l
lemma ZjJ {α : Type} : ∀ (l : List α) (n : Nat), ZiL l n = nth l n
  | [], _ => rfl
  | x :: t, 0 => rfl
  | x :: t, n + 1 => by
    show (bif Nat.beq (n + 1) 0 then some x else ZiL t (n + 1 - 1)) = _
    rw [show Nat.beq (n + 1) 0 = false from rfl, Nat.add_sub_cancel, ZjJ t n]; rfl
abbrev ZbC := List (List Nat × Nat × Nat)
noncomputable def Zgi (l1 l2 : ZbC) : ZbC := List.rec l2 (fun h _ r => h :: r) l1
lemma ZcQ (l2 : ZbC) : ∀ l1, Zgi l1 l2 = l1 ++ l2
  | [] => rfl
  | h :: t => by show h :: Zgi t l2 = _; rw [ZcQ l2 t]; rfl
noncomputable def fmR (f : Nat → ZbC) (l : List Nat) : ZbC := List.rec [] (fun h _ r => Zgi (f h) r) l
lemma Zpt (f : Nat → ZbC) : ∀ l, fmR f l = l.flatMap f
  | [] => rfl
  | h :: t => by show Zgi (f h) (fmR f t) = _; rw [ZcQ, Zpt f t, List.flatMap_cons]
noncomputable def ZiM (w : Nat) (l : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [] (fun x xs r => bif Nat.beq x w then xs else x :: r) l
lemma ZjK (w : Nat) : ∀ l, ZiM w l = ZaW w l
  | [] => rfl
  | x :: t => by show (bif Nat.beq x w then t else x :: ZiM w t) = _; rw [ZjK w t]; rfl
noncomputable def Zrg (s : List Nat) (k m a b : Nat) (rest : List Nat) : ZbC :=
  Zgi (let z := Nat.land a b
    bif Nat.beq z 0 || Nat.beq z full || Zdl z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
   (let z := Nat.lor a b
    bif Nat.beq z 0 || Nat.beq z full || Zdl z s then [] else
    [(z :: a :: b :: rest, k - 1, m), (z :: a :: rest, k - 1, m), (z :: b :: rest, k - 1, m), (z :: rest, k - 1, m)])
lemma ZsJ (s : List Nat) (k m a b : Nat) (rest : List Nat) : Zrg s k m a b rest = ZcK s k m a b rest := by
  unfold Zrg ZcK
  have e10 : Nat.beq 1 0 = false := rfl
  simp only [e10, ZcQ, ZbR, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil, nb, kept, List.append_nil,
    Nat.beq_refl, Bool.false_eq_true, cond_true, cond_false, ite_true, ite_false, List.cons_append, List.nil_append]
noncomputable def Zrh (s : List Nat) (k m a : Nat) (rest : List Nat) : ZbC :=
  let z := Nat.xor a full
  bif Zdl z s then [] else [(z :: a :: rest, k, m - 1), (z :: rest, k, m - 1)]
lemma ZsK (s : List Nat) (k m a : Nat) (rest : List Nat) : Zrh s k m a rest = ZcL s k m a rest := by
  unfold Zrh ZcL
  simp only [ZbR, List.map_cons, List.map_nil, kept, ite_true, Bool.false_eq_true, ite_false]
noncomputable def Zkm (s : List Nat) (k m : Nat) : ZbC :=
  Zgi (bif Nat.blt 0 k then fmR (fun a => fmR (fun b =>
      bif Nat.blt a b then Zrg s k m a b (ZiM b (ZiM a s)) else []) s) s else [])
  (bif Nat.blt 0 m then fmR (fun a => Zrh s k m a (ZiM a s)) s else [])
lemma Zri (s : List Nat) (k m : Nat) : Zkm s k m = Zbl s k m := by
  unfold Zkm Zbl
  simp only [ZcQ, Zpt, ZjK, ZsJ, ZsK]
noncomputable def Zrj (p : Nat → Bool) (l : List Nat) : Bool := List.rec false (fun h _ r => p h || r) l
lemma ZjL (p : Nat → Bool) : ∀ l, Zrj p l = l.any p
  | [] => rfl
  | h :: t => by show (p h || Zrj p t) = _; rw [ZjL p t]; rfl
noncomputable def ZhU (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  Zrj (fun c => bif Nat.blt c 4096 then
      (bif Nat.beq m 0 then Zgh (fun e => !(tbP e (c / 64)) || tbP e (c % 64)) kid else Zgh (fun e => !(xor (tbP e (c / 64)) (tbP e (c % 64)))) kid)
    else Nat.ble m 1 && Zgh (fun e => (!(tbP e ((c - 4096) % 64)) || tbP e ((c - 4096) / 64 % 64)) &&
      (!(tbP e ((c - 4096) / 64 % 64)) || tbP e ((c - 4096) / 4096 % 64)) &&
      (!(tbP e ((c - 4096) / 4096 % 64)) || tbP e ((c - 4096) / 262144 % 64))) kid) CP
lemma ZsL (x y : Bool) : (!(xor x y)) = (x == y) := by cases x <;> cases y <;> rfl
lemma ZiN (T : Nat) (CP kid : List Nat) (m : Nat) : ZhU CP kid m = ZcM T CP kid m := by
  unfold ZhU ZcM ZhT ZdI; rw [ZjL]; congr 1; funext c
  cases Nat.blt c 4096
  · simp only [Bool.cond_false, ZcO]
  · cases Nat.beq m 0 <;> simp only [Bool.cond_true, Bool.cond_false, ZcO, ZsL]
noncomputable def avR (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  List.rec (motive := fun _ => Bool) false (fun x _ r => (Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || r) P
lemma Zpu (u : Bool) (d : Nat) (m : Nat) : ∀ P, avR u d P m = avD u d P m
  | [] => rfl
  | x :: t => by
    show ((Nat.beq x m || (u && Nat.beq x (Nat.xor d m))) || avR u d t m) = _
    rw [Zpu u d m t]; unfold avD; rfl
noncomputable def ZhV (u : Bool) (d : Nat) (P : List Nat) (l : List Nat) : Nat → Option Nat :=
  List.rec (motive := fun _ => Nat → Option Nat) (fun acc => some acc) (fun v _ r acc =>
    bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then r (Nat.add acc 1)
    else bif avR u d P (Nat.land v d) then r acc else none) l
lemma Zdm (u : Bool) (d : Nat) (P : List Nat) : ∀ (l : List Nat) (acc : Nat), ZhV u d P l acc = Zaq u d P l acc
  | [], _ => rfl
  | v :: vs, acc => by
    show (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then ZhV u d P vs (Nat.add acc 1)
      else bif avR u d P (Nat.land v d) then ZhV u d P vs acc else none) = _
    rw [Zaq, Zpu, Zdm u d P vs, Zdm u d P vs]
    cases (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) <;> cases avD u d P (Nat.land v d) <;> rfl
noncomputable def ZiO (k : Nat) (l : List Nat) (c : ZP) : Bool :=
  match ZhV true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
lemma Zpv (k : Nat) (l : List Nat) (c : ZP) : ZiO k l c = ZbA k l c := by
  unfold ZiO ZbA; rw [Zdm]
noncomputable def ZhW (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h (ZbO cuts) then (match ZiL cuts h with | some c => ZiO k kid c | none => false) else
  let h1 := h - ZbO cuts
  bif Nat.blt h1 (ZbO D) then (match ZiL D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq (ZbO e.1) (ZbO kid) && Zgh (fun x => Zdl x e.1) kid
    | none => false) else
  let h2 := h1 - ZbO D
  bif Nat.blt h2 4096 then ZcJ T m (h2 / 64) (h2 % 64) kid else
  match ZiL CH (h2 - 4096) with
  | some c => ZbQ T m c kid
  | none => false
lemma Zrk (T : Nat) (cuts : List ZP) (D : List Zh) (CH : List Nat) (kid : List Nat) (k m h : Nat) :
    ZhW T cuts D CH kid k m h = Zbc T cuts D CH kid k m h := by
  unfold ZhW Zbc; simp only [ZcP, ZjJ, ZcO, ZbR, Zpv]
noncomputable def ZdK (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (ks : ZbC) : List Nat → Option (List Nat) :=
  List.rec (motive := fun _ => List Nat → Option (List Nat)) (fun hs => some hs) (fun x _ r hs =>
    bif Nat.blt (x.2.1 + 1) (ZbO x.1) || ZhU CP x.1 x.2.2 then r hs else
    match hs with
    | [] => none
    | h :: hs' => bif ZhW T cuts D CH x.1 x.2.1 x.2.2 h then r hs' else none) ks
lemma Zcx (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) :
    ∀ (ks : ZbC) (hs : List Nat), ZdK T cuts D CH CP ks hs = Zar T cuts D CH CP ks hs
  | [], _ => rfl
  | (kid, k, m) :: ks, hs => by
    show (bif Nat.blt (k + 1) (ZbO kid) || ZhU CP kid m then ZdK T cuts D CH CP ks hs else
      match hs with
      | [] => none
      | h :: hs' => bif ZhW T cuts D CH kid k m h then ZdK T cuts D CH CP ks hs' else none) = _
    cases hs with
    | nil => rw [Zar.eq_2, ZcP, ZiN T]; simp only [Zcx T cuts D CH CP ks]
    | cons h hs' => rw [Zar.eq_3, ZcP, ZiN T]; simp only [Zrk, Zcx T cuts D CH CP ks]
noncomputable def stR (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (e : Zh) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(Zdl T e.1) then ZdK T cuts D CH CP (Zkm e.1 e.2.1 e.2.2) hs else none
noncomputable def ZdL (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) (D' : List Zh) : List Nat → Bool :=
  List.rec (motive := fun _ => List Nat → Bool) (fun _ => true) (fun e _ r hs =>
    match stR T cuts D CH CP e hs with
    | none => false
    | some hs' => r hs') D'
lemma ZiP (T : Nat) (cuts : List ZP) (D : List Zh) (CH CP : List Nat) :
    ∀ (D' : List Zh) (hs : List Nat), ZdL T cuts D CH CP D' hs = ZcE T cuts D CH CP D' hs
  | [], _ => rfl
  | e :: es, hs => by
    have hst : stR T cuts D CH CP e hs = Zca T cuts D CH CP e hs := by
      unfold stR Zca; rw [ZbR, Zri, Zcx]
    show (match stR T cuts D CH CP e hs with
      | none => false
      | some hs' => ZdL T cuts D CH CP es hs') = _
    rw [hst, ZcE]
    cases Zca T cuts D CH CP e hs with
    | none => rfl
    | some hs' => exact ZiP T cuts D CH CP es hs'
lemma ZiQ {R : List Nat} {Tp T : Nat} {cuts : List ZP} {D : List Zh} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : ZaK T Tp = true) (hcuts : ∀ x ∈ cuts, ZbM true R Tp x) (hD : Zc T D) (hH : ZcN T CP = true)
    (D' : List Zh) (hs : List Nat) (h : ZdL T cuts D CH CP D' hs = true) : Zc T D' :=
  ZiK hT hraw hcuts hD hH D' hs (by rw [← ZiP]; exact h)
def w0 : Nat := 0xaaaaaaaaaaaaaaaa
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xcccccccccccccccc
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xffff0000ffff0000
def w5 : Nat := 0xffffffff00000000
def w6 : Nat := 0xffff000000000000
def w7 : Nat := 0xffffffffcccccccc
def w8 : Nat := 0xcccc0000cccc0000
def w9 : Nat := 0x33333333
def w10 : Nat := 0xf0f0f0f0c0c0c0c0
def w11 : Nat := 0xffff0000cccc0000
def w12 : Nat := 0xcccccccc00000000
def w13 : Nat := 0xeeeeaaaaeeeeaaaa
def w14 : Nat := 0xffffff00ff00ff00
def w15 : Nat := 0xff000000ff000000
def w16 : Nat := 0xffffaaaaffffaaaa
def w17 : Nat := 0xaa00aa00aa00aa00
def w18 : Nat := 0xaaaaaaaa00000000
def w19 : Nat := 0x8888888888888888
def w20 : Nat := 0xf0f00000c0c00000
def w21 : Nat := 0xf0f00000f0f0
def w22 : Nat := 0xeeeeeeeeeeeeeeee
def w23 : Nat := 0xf0f0f0f0f000f000
def w24 : Nat := 0xf000f000f000f000
def w25 : Nat := 0xfffff0f0fffff0f0
def w26 : Nat := 0xffaaffaaffaaffaa
def w27 : Nat := 0xffccff00ffccff00
def w28 : Nat := 0xffffccccffffcccc
def w29 : Nat := 0xf0f00000f0f00000
def w30 : Nat := 0xffffffffaaaaaaaa
def w31 : Nat := 0xffccffccffccffcc
def w32 : Nat := 0xf0f0f000f0f0f000
def w33 : Nat := 0xf0f0f0f3f3f3f3f
def w34 : Nat := 0xcccc0000ffff3333
def w35 : Nat := 0xf0f0f000f000f000
def w36 : Nat := 0xaaaaaaaaaa00aa00
def w37 : Nat := 0xf0f00000f0000000
def w38 : Nat := 0xffffff00ffffff00
def w39 : Nat := 0x1111111111111111
def w40 : Nat := 0xffffffffff00ff00
def w41 : Nat := 0xaaaaaa00aa00aa00
def w42 : Nat := 0xffffffffaa00aa00
def w43 : Nat := 0xffffaaaaaaaaaaaa
def w44 : Nat := 0x1111555511115555
def w45 : Nat := 0xff00ff0000000000
def w46 : Nat := 0xffffff00ffccff00
def w47 : Nat := 0xcccc000000000000
def w48 : Nat := 0xfcfcfcfcfcfcfcfc
def w49 : Nat := 0xeeeeeeeecccccccc
def w50 : Nat := 0xffff0000ffff3333
def w51 : Nat := 0xf0f0f0f0fff0fff
def w52 : Nat := 0xaaaa0000aaaa0000
def w53 : Nat := 0xffffaaaa00000000
def w54 : Nat := 0x4444444444444444
def w55 : Nat := 0xcc00cc00cc00cc
def w56 : Nat := 0xffffffff88888888
def w57 : Nat := 0x1111111133333333
def w58 : Nat := 0xaaaaaaaa88888888
def w59 : Nat := 0xa0a0a0a0a0a0a0a
def w60 : Nat := 0xeecceecceecceecc
def w61 : Nat := 0xffffffffcccc0000
def w62 : Nat := 0xffff0000ff000000
def w63 : Nat := 0xffccccccffcccccc
def w64 : Nat := 0xffaaffaaff00ff00
def w65 : Nat := 0xf0f00000f0f0000
def w66 : Nat := 0xeeeeeeee00000000
def w67 : Nat := 0xff00ff00cc00cc00
def w68 : Nat := 0xffffaaaaeeeeaaaa
def w69 : Nat := 0xcccc8888cccc8888
def w70 : Nat := 0xaaaaaaaabbbbbbbb
def w71 : Nat := 0xffffcccccccccccc
def w72 : Nat := 0xaaa0aaa0aaa0aaa
def w73 : Nat := 0xff00f000ff00f000
def w74 : Nat := 0xcc00cc00cc00cc00
def w75 : Nat := 0xff88ff88ff88ff88
def w76 : Nat := 0xaaaa8888aaaa8888
def w77 : Nat := 0x3333000033330000
def w78 : Nat := 0xff000000ff00
def w79 : Nat := 0xffffffffffff0000
def w80 : Nat := 0xffffff0000000000
def w81 : Nat := 0xf0f0f0f0c000c000
def w82 : Nat := 0xffffaaaacccc8888
def w83 : Nat := 0xfcccfcccfcccfccc
def w84 : Nat := 0xffffffffeeeeeeee
def w85 : Nat := 0xff00ff00ee00ee00
def w86 : Nat := 0x3030303030303030
def w87 : Nat := 0xffccffcc00000000
def w88 : Nat := 0x33ff33ff
def w89 : Nat := 0xffff000033333333
def w90 : Nat := 0xff00cc00ff00cc00
def w91 : Nat := 0xf000f000f000f00
def w92 : Nat := 0xffffffffcc00cc00
def w93 : Nat := 0xeeeeeeeeaaaaaaaa
def w94 : Nat := 0xffffffffffccffcc
def w95 : Nat := 0xccccccccffffffff
def w96 : Nat := 0xaaaaaaaaaa88aa88
def w97 : Nat := 0xf0f0f0f0e0e0e0e0
def w98 : Nat := 0xffaaffaaff88ff88
def w99 : Nat := 0x555511115555
def w100 : Nat := 0x555533337777
def w101 : Nat := 0xfcfc0000fcfc
def w102 : Nat := 0x5544554455445544
def w103 : Nat := 0xffccffcccccccccc
def w104 : Nat := 0xffff0000cc000000
def w105 : Nat := 0xf500f500f500f500
def w106 : Nat := 0xf030f030f030f030
def w107 : Nat := 0xcccccccc88888888
def w108 : Nat := 0xff00ff00aa00aa00
def w109 : Nat := 0xf0f0f0f0f0c0f0c0
def w110 : Nat := 0xffffaa00aa00aa00
def w111 : Nat := 0x11115555113355ff
def w112 : Nat := 0xaaaa0000aaaa
def w113 : Nat := 0xaa88aa88aa88aa88
def w114 : Nat := 0xaaaaaa00aaaaaa00
def w115 : Nat := 0xff00aa00ff00aa00
def w116 : Nat := 0xffaaaaaaffaaaaaa
def w117 : Nat := 0x11111111
def w118 : Nat := 0xeeccaa00eeccaa00
def w119 : Nat := 0xeeeeaaaaeeccaa00
def w120 : Nat := 0xffff00ccffff00cc
def w121 : Nat := 0xa0a0a0a0a0a0a0a0
def w122 : Nat := 0xffaaffaaaaaaaaaa
def w123 : Nat := 0xaaaaaa00aa88aa00
def w124 : Nat := 0xf0f0f000f0c0f000
def w125 : Nat := 0xf0f0f000f0f0f0
def w126 : Nat := 0xff00f000ff00f0
def w127 : Nat := 0xff330000ff330000
def w128 : Nat := 0xf000f000f000f0
def w129 : Nat := 0xff000000ff0000
def w130 : Nat := 0xffaa0000ffaa0000
def w131 : Nat := 0x5555000055550000
def w132 : Nat := 0xc0c0c0c0c0c0c0c0
def w133 : Nat := 0xeeee0000eeee0000
def w134 : Nat := 0xaaaa000000000000
def w135 : Nat := 0xffffcccc00000000
def w136 : Nat := 0xeecceeccaa00aa00
def w137 : Nat := 0xff000000cc000000
def w138 : Nat := 0xffff0000eeee0000
def w139 : Nat := 0xf0f0000000000000
def w140 : Nat := 0xcc0ccc00cc0ccc
def w141 : Nat := 0xff005500ff005500
def w142 : Nat := 0xf0fcf0fcf0fcf0fc
def w143 : Nat := 0xffff3030ffff3030
def w144 : Nat := 0xfff0fff0fff0fff0
def w145 : Nat := 0xffcc0000ffcc0000
def w146 : Nat := 0xcccccccccc00cc00
def w147 : Nat := 0xff00000000000000
def w148 : Nat := 0xffaaffaa00000000
def w149 : Nat := 0xffffffff33333333
def w150 : Nat := 0xf0f0fff0f0f0fff
def w151 : Nat := 0xeeeeeeeeeecceecc
def w152 : Nat := 0xeeeeaaaa00000000
def w153 : Nat := 0xf0f0f00000000000
def w154 : Nat := 0xffff0000ffcc0000
def w155 : Nat := 0xafafafafafffafff
def w156 : Nat := 0xf0f0fff0fff0fff
def w157 : Nat := 0x1111111111331133
def w158 : Nat := 0xfff0ff00ffc0ff00
def w159 : Nat := 0xaa888888aa888888
def w160 : Nat := 0xff000f00ff000f00
def w161 : Nat := 0xf0f0c0c0f0f0c0c
def w162 : Nat := 0xeeeecccceeeecccc
def w163 : Nat := 0xbabababababababa
def w164 : Nat := 0xccc0ccc0ccc0ccc
def w165 : Nat := 0x8a8a8a8a8a8a8a8a
def w166 : Nat := 0xffff8888ffff8888
def w167 : Nat := 0xfaaafaaafaaafaaa
def w168 : Nat := 0x5500550055005500
def w169 : Nat := 0xff00ff00ff000000
def w170 : Nat := 0xffff0000aaaa0000
def w171 : Nat := 0x22222222
def w172 : Nat := 0xff00ff00ff33ff33
def w173 : Nat := 0xeeee0000cccc0000
def w174 : Nat := 0xcccc0000ffff0000
def w175 : Nat := 0xffff0f0fffff3f3f
def w176 : Nat := 0xafafafafbfbfbfbf
def w177 : Nat := 0xc0c00000c0c00000
def w178 : Nat := 0xcfcf0f0fffff3f3f
def w179 : Nat := 0xaa00aa00aa00aa
def w180 : Nat := 0xffccddccffccddcc
def w181 : Nat := 0xf0fff0f0f0fff0f0
def w182 : Nat := 0xf5f5f0f0f5f5f0f0
def w183 : Nat := 0xffff00f0ffff00f0
def w184 : Nat := 0xf0f000f0f0f000f0
def w185 : Nat := 0xff00cc00ff00cc
def w186 : Nat := 0x5555444455554444
def w187 : Nat := 0x88cc88cc88cc88cc
def w188 : Nat := 0xcfcf0000cfcf0000
def w189 : Nat := 0xcccc0000cccc
def w190 : Nat := 0xc0c0c0c0c0c0c0c
def w191 : Nat := 0xfafafafafafafafa
def w192 : Nat := 0xcccccc00cccccc00
def w193 : Nat := 0xffccffccff00ff00
def w194 : Nat := 0xcccccccccccc0000
def w195 : Nat := 0xee00ee00ee00ee00
def w196 : Nat := 0xffffffffffffcccc
def w197 : Nat := 0x33003300
def w198 : Nat := 0xa0a0a0a0a000a000
def w199 : Nat := 0xcccccccc88008800
def w200 : Nat := 0xeecceecc00000000
def w201 : Nat := 0xaa88aa00aa88aa00
def w202 : Nat := 0xaaaaaaaa88008800
def w203 : Nat := 0xffffffffeecceecc
def w204 : Nat := 0xeeeeaaaaaaaaaaaa
def w205 : Nat := 0x11331133
def w206 : Nat := 0xaa00aa00bb33bb33
def w207 : Nat := 0xc0c00000c0000000
def w208 : Nat := 0xf0f00000c0000000
def w209 : Nat := 0xfafaaaaaeaeaaaaa
def w210 : Nat := 0xeeeeaaaaee00aa00
def w211 : Nat := 0x1111555511ff55ff
def w212 : Nat := 0xf544f544f544f544
def w213 : Nat := 0xfff0ccc0fff0ccc
def w214 : Nat := 0xfff0f000fff0f0
def w215 : Nat := 0xfff00f00fff00f0
def w216 : Nat := 0xf0000000f0000000
def w217 : Nat := 0xf3f30000f3f30000
def w218 : Nat := 0xa0a0f0f0a0a0f0f0
def w219 : Nat := 0xf000f0f0f000f0f0
def w220 : Nat := 0xffff0c0cffff0c0c
def w221 : Nat := 0xff0f0000ff0f0000
def w222 : Nat := 0xff0aff0aff0aff0a
def w223 : Nat := 0xff0cff0cff0cff0c
def w224 : Nat := 0xf3f3f0f0f3f3f0f0
def w225 : Nat := 0xcccccc00cccccc
def w226 : Nat := 0xf0ff0f00f0ff0f0
def w227 : Nat := 0xccccfcfcccccfcfc
def w228 : Nat := 0xfcfcccccfcfccccc
def w229 : Nat := 0xf5f50000f5f50000
def w230 : Nat := 0xa0f0a0f0a0f0a0f0
def w231 : Nat := 0x2222222222222222
def w232 : Nat := 0xffffaaaaffff0000
def w233 : Nat := 0xcc88cc88cc88cc88
def w234 : Nat := 0xdddddddddddddddd
def w235 : Nat := 0xc0c0c000c0c0c000
def w236 : Nat := 0xc0c0c0c0c000c000
def w237 : Nat := 0xf000f000c000c000
def w238 : Nat := 0xfafafafaeaeaeaea
def w239 : Nat := 0xf0f0f0f0f0f0c0c0
def w240 : Nat := 0xffff000088880000
def w241 : Nat := 0xffff0000aa000000
def w242 : Nat := 0xffffffffaa88aa88
def w243 : Nat := 0xffffffaaff00ff00
def w244 : Nat := 0xff000000ff003300
def w245 : Nat := 0xffff000033330000
def w246 : Nat := 0x505050515151515
def w247 : Nat := 0xf0f0f0f3fff3fff
def w248 : Nat := 0xdddd1111dddd1111
def w249 : Nat := 0xf0000000c0000000
def w250 : Nat := 0xfa00fa00ea00ea00
def w251 : Nat := 0xcfcf0fffcfcf0fff
def w252 : Nat := 0xeeeeaa00ee00aa00
def w253 : Nat := 0xeeeeaa00eeccaa00
def w254 : Nat := 0x111155ff113355ff
def w255 : Nat := 0x111155ff11ff55ff
def w256 : Nat := 0xaaffaa00aaffaa
def w257 : Nat := 0xccf0fc00ccf0fc
def w258 : Nat := 0xa0aff0a0a0aff0a
def w259 : Nat := 0xa8a0a8a0a8a0a8a
def w260 : Nat := 0xfffff030fffff030
def w261 : Nat := 0xfcc0fcc0fcc0fcc
def w262 : Nat := 0xfcf00cc0fcf00cc
def w263 : Nat := 0xff33f030ff33f030
def w264 : Nat := 0xe0e0e0e0e0e0e0e
def w265 : Nat := 0xf0a0f0a0f0a0f0a
def w266 : Nat := 0xf0c0f0c0f0c0f0c
def w267 : Nat := 0x4444cccc4444cccc
def w268 : Nat := 0x7777000077770000
def w269 : Nat := 0xbbbb0000bbbb0000
def w270 : Nat := 0xf0faf0faf0faf0fa
def w271 : Nat := 0xf4f4f4f4f4f4f4f4
def w272 : Nat := 0xffaa0000ffaa
def w273 : Nat := 0xaaaaaa00aaaaaa
def w274 : Nat := 0xf0ff0000f0ff0000
def w275 : Nat := 0xa0afafa0a0afafa
def w276 : Nat := 0xf00ff000f00ff00
def w277 : Nat := 0xf0fcccc0f0fcccc
def w278 : Nat := 0xfff00000fff0000
def w279 : Nat := 0x3333f0f03333f0f0
def w280 : Nat := 0xcfcfcccccfcfcccc
def w281 : Nat := 0xb0b0b0b0b0b0b0b0
def w282 : Nat := 0xf000ff00f000ff00
def w283 : Nat := 0xf0a0f0a0f0a0f0a0
def w284 : Nat := 0xffff4444ffff4444
def w285 : Nat := 0xff00ffaaff00ffaa
def w286 : Nat := 0xf8f8f8f8f8f8f8f8
def w287 : Nat := 0xddccddccddccddcc
def w288 : Nat := 0x5544444455444444
def w289 : Nat := 0xf500f000f500f000
def w290 : Nat := 0xfdccfdccfdccfdcc
def w291 : Nat := 0xffccfcccffccfccc
def w292 : Nat := 0x5050505050505050
def w293 : Nat := 0x3300330033003300
def w294 : Nat := 0xcccc0c0ccccc0c0c
def w295 : Nat := 0xccccffccccccffcc
def w296 : Nat := 0xecececececececec
def w297 : Nat := 0xfcfc0000fcfc0000
def w298 : Nat := 0xfff00000fff00000
def w299 : Nat := 0x8888000088880000
def w300 : Nat := 0x8888888800000000
def w301 : Nat := 0xcc000000cc000000
def w302 : Nat := 0xeeaaeeaaeeaaeeaa
def w303 : Nat := 0xffffffffff000000
def w304 : Nat := 0xaa88aa88aa00aa00
def w305 : Nat := 0xee00ee00aa00aa00
def w306 : Nat := 0xeecc0000eecc0000
def w307 : Nat := 0xeeeeaaaacccc0000
def w308 : Nat := 0xfafafafafaaafaaa
def w309 : Nat := 0xff88ff8888888888
def w310 : Nat := 0xffeeffeecccccccc
def w311 : Nat := 0xffcc0000cccc0000
def w312 : Nat := 0xffccffccaa88aa88
def w313 : Nat := 0xffccffcceecceecc
def w314 : Nat := 0xffffeeeecccccccc
def w315 : Nat := 0xffffffcccccccccc
def w316 : Nat := 0xffffff00cccccc00
def w317 : Nat := 0xffccff00ff00ff00
def w318 : Nat := 0xeeaaaaaaeeaaaaaa
def w319 : Nat := 0xcccccccc33333333
def w320 : Nat := 0xff000000ff333333
def w321 : Nat := 0xffffffff33003300
def w322 : Nat := 0xcccccccceeeeeeee
def w323 : Nat := 0x3333333333
def w324 : Nat := 0xff333333ff
def w325 : Nat := 0x111133333333
def w326 : Nat := 0x11001133333333
def w327 : Nat := 0x505050505550555
def w328 : Nat := 0xa0a00000a0000000
def w329 : Nat := 0xeeeeaaaacccc8888
def w330 : Nat := 0xf0f0a0a0c0c08080
def w331 : Nat := 0xf0f0f000c0c0c000
def w332 : Nat := 0xf0f0f0c0c0c0c0c0
def w333 : Nat := 0xfafa0000eaea0000
def w334 : Nat := 0xfff00000ffc00000
def w335 : Nat := 0xffffaa00eeccaa00
def w336 : Nat := 0xffffffaaffccff88
def w337 : Nat := 0xcccc0000eeee2222
def w338 : Nat := 0xffff000033003300
def w339 : Nat := 0x55ff113355ff
def w340 : Nat := 0x505555515155555
def w341 : Nat := 0x1111555533337777
def w342 : Nat := 0x8f8f8f8f8fff8fff
def w343 : Nat := 0xcccc0000dddd1111
def w344 : Nat := 0xcccc8888ffffbbbb
def w345 : Nat := 0xcfcf0f0fcfff0fff
def w346 : Nat := 0xeaeaaaaaeaaaaaaa
def w347 : Nat := 0xeaeaaaaaeaeaaaaa
def w348 : Nat := 0xeeeeaa00aa00aa00

def Zdn : Nat := 7378697629483820646
def ZiR : List Nat := [0,1]
def Zvy : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
lemma Zdo : Zz Zdn ZiR Zvy = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zvz : List ZH := []
lemma ZsM : ∀ p ∈ Zvz, Zf true ZiR Zdn p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyH : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkn : ZK := (ZyH.map (ZS true Zvz),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxB : ZI true ZiR Zdn Zkn := ZG (ZC ZsM (by decide +kernel)) (by decide +kernel)
def ZxC : List Nat := [2,4]
def ZxD : List Nat := [1,8]
def ZvA := Zi Zkn.cuts
def ZvB := Zi (Zkn.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvC : ZM true ZiR Zdn Zvy Zkn 0 0 3 2 2 4 5 15 ZxC ZxD ZvA ZvB := ZD Zdo ZxB (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyI : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiS : List (List Nat) := [[w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvD : Zr true Zdn 2 ZiS := Zm (nl := 0) (nx := []) (Zb ZyI 0 []) ZvC (Zt true Zdn 1) rfl rfl (by decide +kernel)
def ZzD := Zi ZiS
set_option maxRecDepth 16384 in
lemma ZzE : 1 = ZiS.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZiT : ZY true ZiR Zdn 3 := Zx Zdo ZvD (by decide +kernel)

def Zcy : Nat := 3182967604875373612
def Zgj : List Nat := [0,1,2]
def ZvE : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zgk : Zz Zcy Zgj ZvE = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvF : Zf true Zgj Zcy (170,3,[1,2],false) := Zo (w := 1) Zgk Zdo ZiT (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrl : List ZH := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsN : ∀ p ∈ Zrl, Zf true Zgj Zcy p := by
  intro p hp
  simp only [Zrl, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvF
set_option maxRecDepth 16384 in
def ZyJ : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zko : ZK := (ZyJ.map (ZS true Zrl),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxE : ZI true Zgj Zcy Zko := ZG (ZC ZsN (by decide +kernel)) (by decide +kernel)
def ZxF : List Nat := [4,8,32]
def ZxG : List Nat := [1,2,16,64,128]
def ZvG := Zi Zko.cuts
def ZvH := Zi (Zko.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvI : ZM true Zgj Zcy ZvE Zko 1 1 31 3 5 32 1057 32767 ZxF ZxG ZvG ZvH := ZD Zgk ZxE (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyK : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiU : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvJ : Zr true Zcy 3 ZiU := Zm (nl := 0) (nx := []) (Zb ZyK 2 [480]) ZvI (Zt true Zcy 2) rfl rfl (by decide +kernel)
def ZzF := Zi ZiU
set_option maxRecDepth 16384 in
lemma ZzG : 1 = ZiU.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zrm : ZY true Zgj Zcy 4 := Zx Zgk ZvJ (by decide +kernel)

def Zcz : Nat := 3241515293398019324
def Zgl : List Nat := [0,1,2,3]
def ZvK : List (Nat × Nat × Nat) := [(0,12,13),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma ZiV : Zz Zcz Zgl ZvK = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvL : Zf true Zgl Zcz (65280,4,[0,1,2],false) := Zo (w := 8) ZiV Zgk Zrm (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrn : List ZH := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsO : ∀ p ∈ Zrn, Zf true Zgl Zcz p := by
  intro p hp
  simp only [Zrn, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvL
set_option maxRecDepth 16384 in
def ZyL : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkp : ZK := (ZyL.map (ZS true Zrn),[],[[]],[2,3,4,5,6,7,10,11,13],[0,1,8,9,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxH : ZI true Zgl Zcz Zkp := ZG (ZC ZsO (by decide +kernel)) (by decide +kernel)
def ZxI : List Nat := [4,8,16,32,64,128,1024,2048,8192]
def ZxJ : List Nat := [1,2,256,512,4096,16384,32768]
def ZvM := Zi Zkp.cuts
def ZvN := Zi (Zkp.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvO : ZM true Zgl Zcz ZvK Zkp 1 1 127 9 7 128 72624976668147841 9223372036854775807 ZxI ZxJ ZvM ZvN := ZD ZiV ZxH (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyM : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiW : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvP : Zr true Zcz 4 ZiW := Zm (nl := 0) (nx := []) (Zb ZyM 2 [1504]) ZvO (Zt true Zcz 3) rfl rfl (by decide +kernel)
def ZzH := Zi ZiW
set_option maxRecDepth 16384 in
lemma ZzI : 1 = ZiW.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvQ : ZY true Zgl Zcz 5 := Zx ZiV ZvP (by decide +kernel)

def ZcA : Nat := 4485090715960753726
def Zgm : List Nat := [0,1,2]
def ZvR : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
lemma ZiX : Zz ZcA Zgm ZvR = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvS : Zf true Zgm ZcA (85,3,[1,2],false) := Zo (w := 0) ZiX Zdo ZiT (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zro : List ZH := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsP : ∀ p ∈ Zro, Zf true Zgm ZcA p := by
  intro p hp
  simp only [Zro, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvS
set_option maxRecDepth 16384 in
def ZyN : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkq : ZK := (ZyN.map (ZS true Zro),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxK : ZI true Zgm ZcA Zkq := ZG (ZC ZsP (by decide +kernel)) (by decide +kernel)
def ZxL : List Nat := [2,4,8,16,32]
def ZxM : List Nat := [1,64,128]
def ZvT := Zi Zkq.cuts
def ZvU := Zi (Zkq.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvV : ZM true Zgm ZcA ZvR Zkq 1 1 7 5 3 8 4681 32767 ZxL ZxM ZvT ZvU := ZD ZiX ZxK (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyO : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZiY : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvW : Zr true ZcA 3 ZiY := Zm (nl := 0) (nx := []) (Zb ZyO 2 [480]) ZvV (Zt true ZcA 2) rfl rfl (by decide +kernel)
def ZzJ := Zi ZiY
set_option maxRecDepth 16384 in
lemma ZzK : 1 = ZiY.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZvX : ZY true Zgm ZcA 4 := Zx ZiX ZvW (by decide +kernel)

def ZcB : Nat := 4539134736135503614
def Zgn : List Nat := [0,1,2,3]
def ZvY : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZiZ : Zz ZcB Zgn ZvY = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZvZ : Zf true Zgn ZcB (65280,4,[0,1,2],false) := Zo (w := 8) ZiZ ZiX ZvX (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrp : List ZH := [(65280,4,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsQ : ∀ p ∈ Zrp, Zf true Zgn ZcB p := by
  intro p hp
  simp only [Zrp, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZvZ
set_option maxRecDepth 16384 in
def ZyP : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkr : ZK := (ZyP.map (ZS true Zrp),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13],[0,8,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxN : ZI true Zgn ZcB Zkr := ZG (ZC ZsQ (by decide +kernel)) (by decide +kernel)
def ZxO : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192]
def ZxP : List Nat := [1,256,16384,32768]
def Zwa := Zi Zkr.cuts
def Zwb := Zi (Zkr.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwc : ZM true Zgn ZcB ZvY Zkr 1 1 15 12 4 16 18764998447377 281474976710655 ZxO ZxP Zwa Zwb := ZD ZiZ ZxN (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyQ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zja : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwd : Zr true ZcB 4 Zja := Zm (nl := 0) (nx := []) (Zb ZyQ 2 [1504]) Zwc (Zt true ZcB 3) rfl rfl (by decide +kernel)
def ZzL := Zi Zja
set_option maxRecDepth 16384 in
lemma ZzM : 1 = Zja.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwe : ZY true Zgn ZcB 5 := Zx ZiZ Zwd (by decide +kernel)

def ZcC : Nat := 790393795055717112
def Zgo : List Nat := [0,1,2,3]
def Zwf : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zjb : Zz ZcC Zgo Zwf = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zwg : Zf true Zgo ZcC (13107,4,[0,2,3],false) := Zo (w := 0) Zjb Zgk Zrm (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrq : List ZH := [(13107,4,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsR : ∀ p ∈ Zrq, Zf true Zgo ZcC p := by
  intro p hp
  simp only [Zrq, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zwg
set_option maxRecDepth 16384 in
def ZyR : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zks : ZK := (ZyR.map (ZS true Zrq),[],[[]],[3,4,5,6,7,9,11],[0,1,2,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxQ : ZI true Zgo ZcC Zks := ZG (ZC ZsR (by decide +kernel)) (by decide +kernel)
def ZxR : List Nat := [8,16,32,64,128,512,2048]
def ZxS : List Nat := [1,2,4,256,1024,4096,8192,16384,32768]
def Zwh := Zi Zks.cuts
def Zwi := Zi (Zks.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwj : ZM true Zgo ZcC Zwf Zks 1 1 511 7 9 512 18049651735527937 9223372036854775807 ZxR ZxS Zwh Zwi := ZD Zjb ZxQ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyS : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjc : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwk : Zr true ZcC 4 Zjc := Zm (nl := 0) (nx := []) (Zb ZyS 2 [1504]) Zwj (Zt true ZcC 3) rfl rfl (by decide +kernel)
def ZzN := Zi Zjc
set_option maxRecDepth 16384 in
lemma ZzO : 1 = Zjc.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwl : ZY true Zgo ZcC 5 := Zx Zjb Zwk (by decide +kernel)

def Zdp : Nat := 16918593107414149834
def Zjd : List Nat := [0,1,2,3]
def Zwm : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,5,13)]
set_option maxHeartbeats 0 in
lemma Zrr : Zz Zdp Zjd Zwm = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwn : List ZH := []
lemma ZsS : ∀ p ∈ Zwn, Zf true Zjd Zdp p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyT : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkt : ZK := (ZyT.map (ZS true Zwn),[],[[]],[1,3,6,7,9,11,13,14,15],[0,2,4,5,8,10,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxT : ZI true Zjd Zdp Zkt := ZG (ZC ZsS (by decide +kernel)) (by decide +kernel)
def ZxU : List Nat := [2,8,64,128,512,2048,8192,16384,32768]
def ZxV : List Nat := [1,4,16,32,256,1024,4096]
def Zwo := Zi Zkt.cuts
def Zwp := Zi (Zkt.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwq : ZM true Zjd Zdp Zwm Zkt 0 0 127 9 7 128 72624976668147841 9223372036854775807 ZxU ZxV Zwo Zwp := ZD Zrr ZxT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyU : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zje : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwr : Zr true Zdp 3 Zje := Zm (nl := 0) (nx := []) (Zb ZyU 0 []) Zwq (Zt true Zdp 2) rfl rfl (by decide +kernel)
def ZzP := Zi Zje
set_option maxRecDepth 16384 in
lemma ZzQ : 1 = Zje.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyV : ZY true Zjd Zdp 4 := Zx Zrr Zwr (by decide +kernel)

def Zdq : Nat := 9870352142957185274
def Zjf : List Nat := [0,1,2,3]
def Zws : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma Zku : Zz Zdq Zjf Zws = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zwt : List ZH := []
lemma ZsT : ∀ p ∈ Zwt, Zf true Zjf Zdq p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def ZyW : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zkv : ZK := (ZyW.map (ZS true Zwt),[],[[]],[1,3,4,5,6,7,11,15],[0,2,8,9,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxW : ZI true Zjf Zdq Zkv := ZG (ZC ZsT (by decide +kernel)) (by decide +kernel)
def ZxX : List Nat := [2,8,16,32,64,128,2048,32768]
def ZxY : List Nat := [1,4,256,512,1024,4096,8192,16384]
def Zwu := Zi Zkv.cuts
def Zwv := Zi (Zkv.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zww : ZM true Zjf Zdq Zws Zkv 0 0 255 8 8 256 72340172838076673 18446744073709551615 ZxX ZxY Zwu Zwv := ZD Zku ZxW (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyX : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjg : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwx : Zr true Zdq 3 Zjg := Zm (nl := 0) (nx := []) (Zb ZyX 0 []) Zww (Zt true Zdq 2) rfl rfl (by decide +kernel)
def ZzR := Zi Zjg
set_option maxRecDepth 16384 in
lemma ZzS : 1 = Zjg.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zwy : ZY true Zjf Zdq 4 := Zx Zku Zwx (by decide +kernel)

def ZcD : Nat := 7957419012188434030
def Zgp : List Nat := [0,1,2]
def Zwz : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,3,7)]
set_option maxHeartbeats 0 in
lemma Zkw : Zz ZcD Zgp Zwz = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZwA : Zf true Zgp ZcD (240,3,[0,1],false) := Zo (w := 4) Zkw Zdo ZiT (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zrs : List ZH := [(240,3,[0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsU : ∀ p ∈ Zrs, Zf true Zgp ZcD p := by
  intro p hp
  simp only [Zrs, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact ZwA
set_option maxRecDepth 16384 in
def ZyY : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zkx : ZK := (ZyY.map (ZS true Zrs),[],[[]],[1,2,3,5,6],[0,4,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZxZ : ZI true Zgp ZcD Zkx := ZG (ZC ZsU (by decide +kernel)) (by decide +kernel)
def Zya : List Nat := [2,4,8,32,64]
def Zyb : List Nat := [1,16,128]
def ZwB := Zi Zkx.cuts
def ZwC := Zi (Zkx.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwD : ZM true Zgp ZcD Zwz Zkx 1 1 7 5 3 8 4681 32767 Zya Zyb ZwB ZwC := ZD Zkw ZxZ (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyZ : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjh : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwE : Zr true ZcD 3 Zjh := Zm (nl := 0) (nx := []) (Zb ZyZ 2 [480]) ZwD (Zt true ZcD 2) rfl rfl (by decide +kernel)
def ZzT := Zi Zjh
set_option maxRecDepth 16384 in
lemma ZzU : 1 = Zjh.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zza : ZY true Zgp ZcD 4 := Zx Zkw ZwE (by decide +kernel)

def Zdr : Nat := 12442509728149187756
def Zji : List Nat := [0,1,2]
def ZwF : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
lemma Zcc : Zz Zdr Zji ZwF = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZwG : List ZH := []
lemma ZsV : ∀ p ∈ ZwG, Zf true Zji Zdr p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zzb : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zky : ZK := (Zzb.map (ZS true ZwG),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyc : ZI true Zji Zdr Zky := ZG (ZC ZsV (by decide +kernel)) (by decide +kernel)
def Zyd : List Nat := [4,8,32,128]
def Zye : List Nat := [1,2,16,64]
def ZwH := Zi Zky.cuts
def ZwI := Zi (Zky.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwJ : ZM true Zji Zdr ZwF Zky 0 0 15 4 4 16 4369 65535 Zyd Zye ZwH ZwI := ZD Zcc Zyc (by decide +kernel)
set_option maxRecDepth 16384 in
def Zzc : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zjj : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwK : Zr true Zdr 2 Zjj := Zm (nl := 0) (nx := []) (Zb Zzc 0 []) ZwJ (Zt true Zdr 1) rfl rfl (by decide +kernel)
def ZzV := Zi Zjj
set_option maxRecDepth 16384 in
lemma ZzW : 1 = Zjj.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zds : ZY true Zji Zdr 3 := Zx Zcc ZwK (by decide +kernel)

def Zcd : Nat := 3327647950551526958
def ZdM : List Nat := [0,1,2]
def Zse : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
lemma Zak : Zz Zcd ZdM Zse = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsf : List ZH := []
lemma Zrt : ∀ p ∈ Zsf, Zf true ZdM Zcd p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyf : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def ZhX : ZK := (Zyf.map (ZS true Zsf),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwL : ZI true ZdM Zcd ZhX := ZG (ZC Zrt (by decide +kernel)) (by decide +kernel)
def ZwM : List Nat := [2,4,8,32]
def ZwN : List Nat := [1,16,64,128]
def ZsW := Zi ZhX.cuts
def ZsX := Zi (ZhX.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsY : ZM true ZdM Zcd Zse ZhX 0 0 15 4 4 16 4369 65535 ZwM ZwN ZsW ZsX := ZD Zak ZwL (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyg : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgq : List (List Nat) := [[w0,w2,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZsZ : Zr true Zcd 2 Zgq := Zm (nl := 0) (nx := []) (Zb Zyg 0 []) ZsY (Zt true Zcd 1) rfl rfl (by decide +kernel)
def Zzd := Zi Zgq
set_option maxRecDepth 16384 in
lemma Zze : 1 = Zgq.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zan : ZY true ZdM Zcd 3 := Zx Zak ZsZ (by decide +kernel)

def Zbf : Nat := 255020220199601034
def Zce : List Nat := [0,1,2,3]
def Zsg : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,0,8)]
set_option maxHeartbeats 0 in
lemma ZcR : Zz Zbf Zce Zsg = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zta : Zf true Zce Zbf (43690,3,[3,2,1],true) := Zo (w := 1) ZcR Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztb : Zf true Zce Zbf (3855,3,[0,3,1],false) := Zo (w := 0) ZcR Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zkz : List ZH := [(43690,3,[3,2,1],true),(3855,3,[0,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zru : ∀ p ∈ Zkz, Zf true Zce Zbf p := by
  intro p hp
  simp only [Zkz, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact Zta
  · exact Ztb
set_option maxRecDepth 16384 in
def Zyh : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def ZhY : ZK := (Zyh.map (ZS true Zkz),[],[[]],[1,3,7,8,9],[0,2,4,5,6,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwO : ZI true Zce Zbf ZhY := ZG (ZC Zru (by decide +kernel)) (by decide +kernel)
def ZwP : List Nat := [2,8,128,256,512]
def ZwQ : List Nat := [1,4,16,32,64,1024,2048,4096,8192,16384,32768]
def Ztc := Zi ZhY.cuts
def Ztd := Zi (ZhY.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjM : ZM true Zce Zbf Zsg ZhY 2 2 2047 5 11 2048 17600780175361 36028797018963967 ZwP ZwQ Ztc Ztd := ZD ZcR ZwO (by decide +kernel)
set_option maxRecDepth 16384 in
def Zsh : List (List Nat) := [[0,2,3,1]]
set_option maxRecDepth 16384 in
def Zgr : List (List Nat) := [[w179,w2,w3,w1],[w0,w2,w48,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zte : Zr true Zbf 3 Zgr := Zm (nl := 0) (nx := []) (Zb Zsh 0 []) ZjM (Zt true Zbf 2) rfl rfl (by decide +kernel)
def Ztf := Zi Zgr
set_option maxRecDepth 16384 in
lemma Ztg : 2 = Zgr.length := rfl
set_option maxRecDepth 16384 in
def Zgs : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zth : Zr true Zbf 4 Zgs := Zm (nl := 2) (nx := Ztf) (Zb Zsh 4 [12816]) ZjM Zte Ztg rfl (by decide +kernel)
def Zzf := Zi Zgs
set_option maxRecDepth 16384 in
lemma Zzg : 1 = Zgs.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsi : ZY true Zce Zbf 5 := Zx ZcR Zth (by decide +kernel)

def Zcf : Nat := 12154274953883855020
def ZdN : List Nat := [0,1,2,3]
def Zsj : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZhZ : Zz Zcf ZdN Zsj = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsk : List ZH := []
lemma Zrv : ∀ p ∈ Zsk, Zf true ZdN Zcf p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyi : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zia : ZK := (Zyi.map (ZS true Zsk),[],[[]],[2,3,5,7,11,13,15],[0,1,4,6,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwR : ZI true ZdN Zcf Zia := ZG (ZC Zrv (by decide +kernel)) (by decide +kernel)
def ZwS : List Nat := [4,8,32,128,2048,8192,32768]
def ZwT : List Nat := [1,2,16,64,256,512,1024,4096,16384]
def Zti := Zi Zia.cuts
def Ztj := Zi (Zia.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztk : ZM true ZdN Zcf Zsj Zia 0 0 511 7 9 512 18049651735527937 9223372036854775807 ZwS ZwT Zti Ztj := ZD ZhZ ZwR (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyj : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def Zgt : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Ztl : Zr true Zcf 3 Zgt := Zm (nl := 0) (nx := []) (Zb Zyj 0 []) Ztk (Zt true Zcf 2) rfl rfl (by decide +kernel)
def Zzh := Zi Zgt
set_option maxRecDepth 16384 in
lemma Zzi : 1 = Zgt.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsl : ZY true ZdN Zcf 4 := Zx ZhZ Ztl (by decide +kernel)

def ZJ : Nat := 773485230361934008
def Zaa : List Nat := [0,1,2,3,4]
def Zsm : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,6,14),(4,0,16)]
set_option maxHeartbeats 0 in
lemma Zae : Zz ZJ Zaa Zsm = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Ztm : Zf true Zaa ZJ (858993459,5,[0,2,4,3],false) := Zo (w := 0) Zae ZiV ZvQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztn : Zf true Zaa ZJ (2863311530,5,[1,2,4,3],false) := Zo (w := 1) Zae ZiZ Zwe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zto : Zf true Zaa ZJ (4278255360,5,[0,1,2,4],false) := Zo (w := 8) Zae Zjb Zwl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztp : Zf true Zaa ZJ (65535,4,[2,0,1,3],false) := Zo (w := 0) Zae Zrr ZyV (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztq : Zf true Zaa ZJ (4294901760,4,[3,2,1,0],true) := Zo (w := 16) Zae Zku Zwy (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztr : Zf true Zaa ZJ (572662306,4,[2,4,3],false) := Zo (w := 1) Zae Zkw Zza (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zts : Zf true Zaa ZJ (1431655765,5,[2,3,1,4],false) := Zo (w := 0) Zae ZcR Zsi (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztt : Zf true Zaa ZJ (252645135,4,[0,4,1,3],false) := Zo (w := 0) Zae ZhZ Zsl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztu : Zf true Zaa ZJ (855651072,4,[0,2,4],false) := Zo (w := 8) Zae Zgk Zrm (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Ztv : Zf true Zaa ZJ (3233857728,3,[0,3,4],false) := Zo (w := 6) Zae Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrw : Zf true Zaa ZJ (255,3,[0,2,1],false) := Zo (w := 0) Zae Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrx : Zf true Zaa ZJ (1347440720,3,[4,1,3],true) := Zo (w := 4) Zae Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zry : Zf true Zaa ZJ (983055,3,[0,4,1],false) := Zo (w := 0) Zae Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zrz : Zf true Zaa ZJ (3422604288,3,[0,2,4],false) := Zo (w := 10) Zae Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrA : Zf true Zaa ZJ (2852170240,4,[1,2,4],false) := Zo (w := 9) Zae ZiX ZvX (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrB : Zf true Zaa ZJ (286331153,3,[2,4,3],false) := Zo (w := 0) Zae Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrC : Zf true Zaa ZJ (570434048,3,[2,4],false) := Zo (w := 9) Zae Zdo ZiT (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkA : List ZH := [(858993459,5,[0,2,4,3],false),(2863311530,5,[1,2,4,3],false),(4278255360,5,[0,1,2,4],false),(65535,4,[2,0,1,3],false),(4294901760,4,[3,2,1,0],true),(572662306,4,[2,4,3],false),(1431655765,5,[2,3,1,4],false),(252645135,4,[0,4,1,3],false),(855651072,4,[0,2,4],false),(3233857728,3,[0,3,4],false),(255,3,[0,2,1],false),(1347440720,3,[4,1,3],true),(983055,3,[0,4,1],false),(3422604288,3,[0,2,4],false),(2852170240,4,[1,2,4],false),(286331153,3,[2,4,3],false),(570434048,3,[2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrD : ∀ p ∈ ZkA, Zf true Zaa ZJ p := by
  intro p hp
  simp only [ZkA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Ztm
  · exact Ztn
  · exact Zto
  · exact Ztp
  · exact Ztq
  · exact Ztr
  · exact Zts
  · exact Ztt
  · exact Ztu
  · exact Ztv
  · exact Zrw
  · exact Zrx
  · exact Zry
  · exact Zrz
  · exact ZrA
  · exact ZrB
  · exact ZrC
set_option maxRecDepth 16384 in
def Zyk : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(1,[(0,1,3)]),(10,[]),(11,[]),(12,[]),(6,[(2,0,3)]),(13,[]),(14,[]),(15,[]),(16,[]),(6,[(1,1,2)])]
set_option maxRecDepth 16384 in
def Zib : ZK := (Zyk.map (ZS true ZkA),[],[[]],[3,4,5,7,11,12,13,14,15,16,17,19,20,21,23,25,27],[0,1,2,6,8,9,10,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwU : ZI true Zaa ZJ Zib := ZG (ZC ZrD (by decide +kernel)) (by decide +kernel)
def ZwV : List Nat := [8,16,32,128,2048,4096,8192,16384,32768,65536,131072,524288,1048576,2097152,8388608,33554432,134217728]
def ZwW : List Nat := [1,2,4,64,256,512,1024,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def Ztw := Zi Zib.cuts
def Ztx := Zi (Zib.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZaR : ZM true Zaa ZJ Zsm Zib 20 20 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) ZwV ZwW Ztw Ztx := ZD Zae ZwU (by decide +kernel)
set_option maxRecDepth 16384 in
def ZbJ : List (List Nat) := [[18,5,11,9,8,13,6,4,16,15,12,7,17,14,20,21],[22,23,24,25,26,27,29,28,30,31,32,36,33,39,38,34],[37,35,42,45,47,46,44,43,41,48,40,3,53,52,54,50],[49,51,56,55,57,59,58,76,70,74,75,71,72,63,67,77],[68,60,61,64,62,65,66,73,69,19,165,78,79,141,149,92],[109,93,89,122,124,90,95,133,91,142,143,144,150,153,94,88],[86,179,96,84,81,80,82,87,85,83,123,118,148,104,103,138],[139,110,97,108,107,145,112,147,113,157,158,166,114,151,136,98],[154,105,181,115,155,180,152,99,156,167,168,171,134,130,174,135],[146,127,159,128,100,131,172,160,175,163,120,121,137,176,111,116],[140,117,101,161,102,162,178,106,119,126,129,132,125,170,169,164],[173,177,195,189,197,198,200,199,194,192,186,183,184,202,190,204],[205,191,182,196,187,206,193,188,213,208,10,2,214,207,209,185],[201,203,211,212,210,215,278,289,290,292,280,243,260,220,228,216],[217,244,249,284,286,1,232,272,265,240,266,273,283,281,245,262],[257,256,269,259,258,255,271,248,242,238,241,234,235,237,229,230],[221,285,0,263,267,233,261,239,293,268,294]]
set_option maxRecDepth 16384 in
def Zgu : List (List Nat) := [[w101,w102,w24,w4],[w24,w212,w48,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zty : Zr true ZJ 3 Zgu := Zm (nl := 0) (nx := []) (Zb ZbJ 0 []) ZaR (Zt true ZJ 2) rfl rfl (by decide +kernel)
def Ztz := Zi Zgu
set_option maxRecDepth 16384 in
lemma ZtA : 2 = Zgu.length := rfl
set_option maxRecDepth 16384 in
def Zgv : List (List Nat) := [[w59,w2,w15,w26,w25],[w72,w3,w83,w26,w4],[w54,w76,w3,w90,w4],[w21,w72,w2,w1,w28],[w21,w54,w2,w105,w4],[w21,w102,w2,w24,w4],[w101,w0,w24,w31,w4],[w55,w159,w3,w15,w4],[w55,w76,w3,w15,w4],[w55,w0,w3,w160,w28],[w125,w59,w2,w26,w4],[w72,w24,w48,w31,w4],[w102,w24,w48,w4],[w21,w213,w0,w2,w1],[w101,w102,w3,w1,w4],[w256,w0,w3,w63,w4],[w257,w0,w3,w1,w28],[w125,w161,w0,w2,w1],[w214,w0,w2,w24,w25],[w258,w0,w2,w1,w25],[w259,w2,w1,w4,w260],[w261,w0,w24,w48,w4],[w262,w0,w2,w3,w15],[w215,w0,w2,w15,w25],[w213,w0,w2,w3,w15],[w0,w2,w3,w15,w263],[w0,w106,w63,w4],[w0,w3,w15,w63,w120],[w2,w24,w3,w212,w4],[w140,w0,w3,w73,0xffff0cccffff0ccc],[w140,w0,0xf0fcfcfcf0fcfcfc,w73,w4],[w102,w3,w141,w180,w4],[w2,w3,w105,w212,w4],[w2,w3,0xf555c444f555c444,w1,w4],[w2,w3,0xfaaaf888faaaf888,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjN : Zr true ZJ 4 Zgv := Zm (nl := 2) (nx := Ztz) (Zb ZbJ 19 [0x33b32e04b4b3b0e3,0x1b4b0335503b]) ZaR Zty ZtA rfl (by decide +kernel)
def ZjO := Zi Zgv
set_option maxRecDepth 16384 in
lemma ZjP : 35 = Zgv.length := rfl
set_option maxRecDepth 16384 in
def Zha : List (List Nat) := [[w0,w2,w3,w90,w4],[w0,w2,w3,w73,w4],[w0,w3,w83,w1,w4],[w0,w3,w1,w63,w4],[w126,w0,w2,w3,w73,w4],[w0,w2,w216,w3,w1,w28],[w0,w2,w216,w3,w26,w4],[w21,w55,w0,w3,w1,w28],[w21,w59,w54,w2,w1,w4],[w21,w59,w2,w1,w26,w4],[w21,w77,w121,w0,w2,w1],[w21,w54,w0,w3,w1,w28],[w21,w121,w0,w2,w1,w28],[w21,w0,w2,w24,w1,w28],[w21,w0,w2,w24,w26,w4],[w21,w0,w2,w24,w31,w4],[w21,w0,w2,w3,w217,w1],[w21,w0,w2,w181,w1,w4],[w21,w0,w2,w182,w1,w4],[w78,w59,w0,w2,w1,w25],[w55,w65,w0,w2,w3,w15],[w55,w0,w2,w3,w15,w25],[w55,w0,w29,w3,w1,w28],[w55,w0,w3,w48,w15,w4],[w55,w0,w3,w15,w63,w4],[w55,w0,w3,w15,w4,w28],[w55,w0,w3,w90,w4],[w55,w0,w3,w63,w4],[w126,w0,w2,w24,w4,w25],[w126,w0,w2,w3,w15,w25],[w59,w0,w2,w15,w1,w25],[w59,w2,w24,w3,w26,w4],[w59,w2,w3,w15,w26,w4],[w59,w2,w1,w26,w4,w25],[w72,w2,w24,w3,w26,w4],[w65,w0,w2,w3,w15,w26],[w65,w0,w2,w3,w1,w183],[w54,w52,w3,w1,w4,w28],[w54,w76,w3,w1,w4,w28],[w54,w0,w29,w3,w1,w28],[w54,w162,w3,w1,w4],[w218,w0,w2,w1,w4,w25],[w0,w2,w24,w3,w15,w28],[w0,w2,w24,w181,w4],[w0,w2,w24,w48,w15,w4],[w0,w2,w24,w15,w25],[w0,w2,w24,w26,w4,w25],[w0,w2,w219,w1,w4,w25],[w0,w2,w29,w3,w1,w220],[w0,w2,w3,w15,w26,w25],[w0,w2,w3,w15,w120],[w0,w2,w3,w15,w183],[w0,w2,w3,w1,w221,w25],[w0,w24,w48,w31,w4],[w0,w106,w48,w1,w4],[w0,w3,w1,w127,w28],[w163,w3,w48,w1,w4],[w2,w3,w105,w26,w4],[w112,w0,w3,w83,w1,w4],[w112,w0,w3,w1,w63,w4],[w21,w72,w2,w1,w4],[w21,w264,w0,w2,w1,w4],[w21,w265,w0,w2,w1,w4],[w21,w266,w0,w2,w1,w4],[w21,w267,w0,w3,w1,w4],[w21,w102,w2,w3,w1,w4],[w21,w268,w0,w2,w3,w1],[w21,w113,w2,w3,w1,w4],[w21,w0,w269,w2,w3,w1],[w21,w0,w2,w3,w1,w127],[w21,w0,w2,w3,w222,w4],[w21,w0,w2,w3,w223,w4],[w21,w0,w2,w270,w1,w4],[w21,w0,w2,w142,w1,w4],[w21,w0,w2,w271,w1,w4],[w21,w0,w2,w105,w4],[w21,w0,w162,w3,w1,w4],[w101,w55,w0,w3,w1,w4],[w101,w91,w0,w2,w1,w4],[w101,w54,w0,w3,w1,w4],[w101,w0,w2,w24,w1,w4],[w101,w0,w22,w3,w1,w4],[w101,w0,w3,w1,w31,w4],[w78,w161,w0,w2,w3,w1],[w78,w0,w2,w3,w224,w1],[w272,w65,w0,w2,w3,w1],[w273,w0,w3,w1,w63,w4],[w55,w161,w0,w3,w1,w4],[w55,w76,w3,w1,w4],[w55,w0,w2,w3,w160,w4],[w55,w0,w2,w3,w73,w4],[w225,w0,w3,w1,w4,w25],[w128,w0,w2,w3,w274,w4],[w128,w0,w3,w63,w4],[w125,w59,w0,w2,w1,w4],[w125,w77,w0,w2,w3,w1],[w125,w0,w2,w3,w1,w28],[w125,w0,w2,w3,w26,w4],[w129,w0,w2,w184,w3,w4],[w185,w76,w2,w3,w4],[w185,w0,w2,w29,w3,w4],[w126,w0,w2,w29,w3,w4],[w214,w0,w2,w3,w1,w4],[0xffff0000ffff00,w0,w2,w3,w4],[w275,w0,w2,w3,w1,w4],[w72,w164,w3,w1,w4],[w72,w0,w3,w83,w1,w4],[w72,w2,w24,w3,w31,w4],[w72,w2,w24,w48,w1,w4],[w72,w2,w3,w83,w1,w4],[w72,w2,w3,w1,w4,w28],[w72,w2,w1,w4,w25],[w72,w3,w83,w1,w4],[0xc0cfcfc0c0cfcfc,w0,w2,w3,w1,w4],[w164,w0,w3,w15,w4],[w164,w0,w3,w1,w4,w25],[w91,w0,w2,w1,w4,w143],[w276,w0,w2,w3,w1,w28],[w65,w0,w2,w106,w1,w4],[w65,w0,w2,w3,w1,w120],[w161,w0,w2,w3,w15,w1],[w277,w0,w2,w3,w1,w4],[w226,w0,w2,w3,w1],[w226,w0,w2,w3,w1,w4],[w226,w0,w2,w1,w4],[0xff00ff00ff00ff0,w0,w2,w3,w4],[w278,w0,w2,w3,w26,w4],[w215,w0,w2,w3,w1,w4],[w77,w0,w2,w184,w3,w1],[0x3333cccc3333cccc,w0,w3,w1,w4],[w279,w0,w2,w3,w1,w4],[0x3c3c3c3c3c3c3c3c,w0,w3,w1,w4],[w54,w0,w2,w3,w73,w4],[w54,w0,w227,w3,w1,w4],[w54,w0,w280,w3,w1,w4],[w54,w0,w3,w228,w1,w4],[w54,w0,w3,w90,w4,w28],[w54,w2,w3,w105,w4],[w54,w2,w3,w229,w1,w4],[w102,w2,w24,w3,w4],[w102,w2,w29,w3,w1,w4],[w102,w3,w48,w1,w4],[w102,w3,w1,w4,w28],[w186,w2,w29,w3,w1,w4],[w186,w2,w3,w90,w4],[0x5555aaaa5555aaaa,w2,w3,w1,w4],[0x5a5a5a5a5a5a5a5a,w2,w3,w1,w4],[w187,w0,w3,w15,w4],[w187,w0,w3,w1,w4,w25],[w165,w2,w188,w3,w1,w4],[w165,w2,w3,w1,w4,w143],[w230,w0,w2,w1,w4,w25],[w113,w2,w29,w3,w1,w4],[w76,w0,w2,w3,w90,w4],[w76,w2,w24,w3,w1,w4],[w76,w2,w29,w3,w1,w4],[w76,w2,w3,w15,w1,w4],[w76,w2,w3,w90,w4],[w76,w3,w1,w31,w4],[w0,0xaaaaf0f0aaaaf0f0,w2,w3,w1,w4],[w0,w281,w2,w1,w4,w25],[w0,w2,w24,w1,w4,w143],[w0,w2,w282,w3,w26,w4],[w0,w2,w106,w15,w4],[w0,w2,w106,w1,w4,w25],[w0,w2,w283,w1,w4,w25],[w0,w2,w29,w3,w1,w120],[w0,w2,w29,w3,w1,w284],[w0,w2,w29,w3,w1,w166],[w0,w2,w29,w3,w285,w4],[w0,w2,w29,w3,w222,w4],[w0,w2,w29,w3,w223,w4],[w0,w2,w29,w142,w1,w4],[w0,w2,w29,w286,w1,w4],[w0,w2,w184,w3,w1,w28],[w0,w2,0xf0f0aaaaf0f0aaaa,w3,w1,w4],[w0,w2,w3,w224,w15,w1],[w0,w2,w3,0xfafa0a0afafa0a0a,w1,w4],[w0,w2,w3,0xfcfc0c0cfcfc0c0c,w1,w4],[w0,w2,w3,w160,w1,w28],[w0,w2,w3,w160,w26,w4],[w0,w2,w3,w73,w26,w4],[w0,w2,w3,w1,w127,w25],[w0,w2,w3,w1,w130,w25],[w0,w2,w105,w4,w25],[w0,w2,w229,w1,w25],[w0,w287,w24,w3,w4],[w0,w24,w3,w83,w26,w4],[w0,w24,w3,w63,w4],[w0,w3,w15,w26,w63,w4],[w0,w3,w90,w63,w4],[w163,w2,w188,w3,w1,w4],[w163,w2,w3,w1,w4,w143],[w2,w3,w167,w15,w4],[w2,w3,w167,w1,w4,w25],[w3,w167,w83,w1,w4],[w21,w275,w0,w2,w1,w4],[w21,w279,w0,w2,w3,w1],[0xf0fc0000f0fc,w0,w2,w142,w1,w4],[0xfccc0000fccc,w0,w3,w83,w1,w4],[0xaaf0fa00aaf0fa,w0,w2,w3,w1,w4],[w256,w0,w2,w3,w15,w4],[0xc0f0f000c0f0f0,w0,w2,w3,w1,w127],[w140,w0,w2,w3,w73,w4],[w140,w0,w3,w73,w4],[w140,w0,w3,w73,w4,w25],[w140,w0,w3,w1,w4,w25],[0xcc88cc00cc88cc,w0,w3,w141,w4],[w257,w0,w2,w3,w1,w4],[0xfcfcfc00fcfcfc,w0,w2,w3,w1,w4],[w214,w0,w2,w3,w1,w25],[0x8cc08cc08cc08cc,w0,w3,w105,w4],[w258,w0,w2,w3,w1,w4],[w259,w2,w106,w1,w4],[0xf0affaa0f0affaa,w0,w2,w3,w1,w4],[0xf0cffcc0f0cffcc,w0,w2,w3,w1,w4],[0xf0f000c0f0f000c,w0,w2,w3,w1,w120],[w277,w0,w2,w29,w3,w1],[w261,w0,w2,w24,w3,w4],[0xfcf00000fcf0000,w0,w2,w106,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpw : Zr true ZJ 5 Zha := Zm (nl := 35) (nx := ZjO) (Zb ZbJ 459 [0xc610e4374e32243,0xb41c36b31237b1bb,0x58c557c22c238b32,0xc30e43e94cbab9c5,0x3bdb83b0e2a23e9a,0x21ea05b141b4b3b2,0xe2992e41e29bc008,0x53b422a3c2cc2993,0xe0eb04240e50e49c,0x10e0b9b33dc44fb1,0x1b1b221e0111e945,0x6b2b2baa242460e2,0x1e27b2b338b31322,0xe1b1249b4c9b2233,0x2753bb70b0cb0e02,0x45c4db22e90e5423,0x1b32440e3004e9db,0xeb0eb0ec4b31e25e,0xba0e21ea826b1d6,0x440e20e410e24b0b,0x450e45c4545540e5,0x31b0e382d665b653,0x30e8ec880e37b31b,0x138b30e40e3fb344,0xe14c2e3fb431e13,0xe5442299111e94e3,0x331363d5b3245540,0xe30ee0f995b3cb1,0x1e4ac541e54550e1,0xbb114245455a40e5,0xe2335534e2334242,0xb221e90e20e00e30,0xe36c21e32e533224,0x280e520e50022441,0x5d3354d327536c32,0x1e020e1b455450e2,0xe032e1b53c440c11,0xc110e50e82c32e20,0x5dc384855f]) ZaR ZjN ZjP rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zhb : List (List Nat) := [[w262,w0,w2,w3,w1,w4],[w215,w0,w2,w1,w4,w25],[w213,w0,w2,w3,w1,w4],[0x3030baba3030baba,w0,w2,w3,w1,w4],[0x4444f4f44444f4f4,w0,w2,w3,w1,w4],[0x4f4f44444f4f4444,w0,w2,w3,w1,w4],[w288,w3,w15,w1,w63,w4],[w288,w3,w1,w63,w4],[0x5f5f4c4c5f5f4c4c,w0,w2,w3,w1,w4],[0x8888f8f88888f8f8,w0,w2,w3,w1,w4],[0xa888a888a888a888,w0,w3,w83,w1,w4],[w159,w0,w3,w1,w63,w4],[w159,w2,w3,w15,w1,w4],[w159,w3,w15,w1,w63,w4],[w159,w3,w1,w63,w4],[w0,0xaaffa0f0aaffa0f0,w2,w3,w1,w4],[w0,0xb3b3a0a0b3b3a0a0,w2,w3,w1,w4],[w0,0xbaba3030baba3030,w2,w3,w1,w4],[w0,0xbbbb8888bbbb8888,w3,w1,w4,w28],[w0,0xbbbbb0b0bbbbb0b0,w2,w3,w1,w4],[w0,w2,0xf000faaaf000faaa,w3,w1,w4],[w0,w2,w106,w1,w4,w260],[w0,w2,0xf0a0ffaaf0a0ffaa,w3,w1,w4],[w0,w2,w29,w3,0xff0affaaff0affaa,w4],[w0,w2,0xf0f000c0f0f000c0,w3,w1,w120],[w0,w2,w3,0xf0fa00aaf0fa00aa,w1,w4],[w0,w2,w3,0xf0fc00ccf0fc00cc,w1,w4],[w0,w2,w3,0xf100f100f100f100,w4],[w0,w2,w3,0xf300f000f300f000,w4],[w0,w2,w3,0xf4f44444f4f44444,w1,w4],[w0,w2,w3,w289,w4],[w0,w2,w3,0xf8f88888f8f88888,w1,w4],[w0,w2,w3,0xfcfc00fcfcfc00fc,w1,w4],[w0,w2,w3,w15,0xffcc00ccffcc00cc,w4],[w0,w2,w3,0xff004400ff004400,w4],[w0,w2,w3,0xff005000ff005000,w4],[w0,w2,w3,w141,w180,w4],[w0,w2,w3,0xff00c000ff00c000,w4],[w0,w2,w3,0xff00cf00ff00cf00,w4],[w0,w2,w3,w73,0xffaafaaaffaafaaa,w4],[w0,w2,w3,0xff00fc00ff00fc00,w4],[w0,w2,w3,w1,0xff0a0a0aff0a0a0a,w4],[w0,w2,w3,w1,w127,0xfff3f0f0fff3f0f0],[w0,w2,w3,w1,w263,w4],[w0,w2,w3,w1,0xffaa0f0affaa0f0a,w4],[w0,w2,w3,w1,0xffaaf0a0ffaaf0a0,w4],[w0,w2,w3,w1,0xffcc0f0cffcc0f0c,w4],[w0,w2,0xf0fc0000f0fc0000,w142,w1,w4],[w0,w2,w289,w182,w4],[w0,0xccccfcccccccfccc,w3,w1,w4],[w0,0xcfcccccccfcccccc,w3,w1,w4],[w0,w3,w105,w290,w4],[w0,w3,0xfcccccccfccccccc,w1,w4],[w0,w3,0xfcecfcecfcecfcec,w1,w4],[w0,w3,w290,w1,w4],[w0,w3,w141,w180,w4],[w0,w3,w73,w291,w4],[w0,w3,w1,w180,w4],[w0,w3,w1,w291,w4],[w0,w3,w1,0xffeeccccffeecccc,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpx : Zr true ZJ 5 Zhb := Zm (nl := 35) (nx := ZjO) (Zb ZbJ 113 [0xbc1c32e062cc7c11,0xab0300e15e30e011,0xe1524991e300ab0,0x223311455fc88100,0x5aa0e020e30e20e3,0x1e20061e20e4222e,0x20e031318c0e5423,0x22e3221e3221e00e,0xe31b0e56de0f4e32,0x1fe321]) ZaR ZjN ZjP rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zgw : List (List Nat) := (Zha ++ Zhb)
set_option maxRecDepth 16384 in
lemma ZjQ : Zr true ZJ 5 Zgw := (Zcn Zpw Zpx)
def ZjR := Zi Zgw
set_option maxRecDepth 16384 in
lemma ZjS : 280 = Zgw.length := rfl
set_option maxRecDepth 16384 in
def Zhc : List (List Nat) := [[w21,w0,w2,w29,w1,w4],[w21,w0,w2,w3,w1,w25],[w78,w0,w2,w3,w15,w4],[w91,w0,w2,w24,w3,w4],[w65,w0,w2,w29,w3,w1],[w65,w0,w2,w1,w4,w25],[w86,w0,w3,w48,w1,w4],[w77,w0,w3,w1,w4,w28],[0xf0000000f00,w0,w2,w3,w1,w4],[0x303000003030,w0,w2,w3,w1,w4],[0x330000003300,w0,w2,w3,w1,w4],[0xf0000000f000,w0,w2,w3,w1,w4],[0x300030003000300,w0,w2,w3,w1,w4],[0x303000003030000,w0,w2,w3,w1,w4],[0xf0000000f000000,w0,w2,w3,w1,w4],[0x3000300030003000,w0,w2,w3,w1,w4],[0x3030000030300000,w0,w2,w3,w1,w4],[0x3300000033000000,w0,w2,w3,w1,w4],[w0,w2,w216,w3,w1,w4],[w0,w2,w3,w1,w4,0xfffffcfcfffffcfc],[w112,w86,w0,w2,w3,w1,w4],[w112,w77,w0,w2,w3,w1,w4],[w112,w131,w2,w3,w1,w4],[w112,w0,w2,w24,w3,w1,w4],[w112,w0,w2,w29,w3,w1,w4],[w112,w0,w2,w3,w15,w1,w4],[w189,w65,w0,w2,w3,w1,w4],[w189,w77,w0,w3,w1,w4],[w189,w0,w2,w29,w3,w1,w4],[w21,w179,w0,w2,w3,w1,w4],[w21,w55,w0,w2,w3,w1,w4],[w21,w129,w0,w2,w3,w1,w4],[w21,w59,w0,w2,w3,w1,w4],[w21,w59,w0,w2,w1,w4],[w21,w190,w0,w2,w3,w1,w4],[w21,w91,w0,w2,w1,w4],[w21,w65,w0,w2,w3,w1],[w21,w65,w0,w2,w3,w1,w4],[w21,w65,w0,w2,w1,w4],[w21,w231,w0,w2,w3,w1,w4],[w21,w77,w0,w2,w3,w1],[w21,w77,w0,w2,w3,w1,w4],[w21,w54,w0,w2,w3,w1,w4],[w21,w131,w0,w2,w3,w1,w4],[w21,w19,w0,w2,w3,w1,w4],[w21,w121,w0,w2,w1,w4],[w21,w52,w0,w2,w3,w1,w4],[w21,w0,w8,w2,w3,w1,w4],[w21,w0,w2,w22,w3,w1,w4],[w21,w0,w2,w24,w1,w4],[w21,w0,w2,w3,w191,w1,w4],[w21,w0,w2,w3,w48,w1,w4],[w21,w0,w2,w3,w1,w26,w4],[w21,w0,w2,w3,w1,w31,w4],[w21,w0,w2,w3,w1,w4],[w21,w0,w2,w3,w1,w28],[w78,w129,w0,w2,w3,w4],[w78,w59,w0,w2,w3,w1,w4],[w78,w65,w0,w2,w3,w1],[w78,w77,w0,w2,w3,w1],[w78,w0,w2,w3,w48,w1,w4],[w78,w0,w2,w3,w1,w4],[w78,w0,w2,w3,w1,w28],[w78,w0,w2,w3,w1,w25],[w179,w0,w2,w29,w3,w1,w4],[w55,w65,w0,w2,w3,w1,w4],[w55,w0,w2,w29,w3,w1,w4],[w55,w0,w2,w3,w15,w4],[w55,w0,w2,w3,w1,w4,w25],[w55,w0,w3,w48,w1,w4],[w55,w0,w3,w1,w4,w28],[w128,w91,w0,w2,w3,w4],[w128,w65,w0,w2,w3,w1,w4],[w128,w0,w2,w3,w15,w4],[w128,w0,w2,w3,w1,w4,w25],[w129,w0,w2,w24,w3,w4],[w129,w0,w2,w3,w1,w4,w25],[w59,w54,w2,w3,w1,w4],[w59,w292,w2,w3,w1,w4],[w59,w0,w2,w24,w3,w1,w4],[w59,w0,w2,w29,w3,w1,w4],[w59,w0,w2,w3,w15,w1,w4],[w59,w0,w2,w1,w4,w25],[w59,w2,w3,w1,w26,w4],[w190,w86,w0,w3,w1,w4],[w190,w0,w2,w29,w3,w1,w4],[w91,w86,w0,w2,w1,w4],[w91,w0,w2,w3,w1,w4],[w91,w0,w2,w48,w1,w4],[w91,w0,w2,w1,w4,w25],[w65,w54,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w15,w1],[w65,w0,w2,w3,w1,w26,w4],[w65,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w1,w4,w16],[w231,w0,w2,w29,w3,w1,w4],[w86,w52,w0,w2,w3,w1,w4],[w86,w0,w2,w24,w1,w4],[w86,w0,w2,w3,w1,w4],[w293,w0,w2,w24,w3,w4],[w77,w121,w0,w2,w3,w1,w4],[w77,w0,w2,w29,w3,w1],[w77,w0,w2,w3,w15,w1],[w77,w0,w2,w3,w1,w4],[w54,w52,w2,w3,w1,w4],[w54,w0,w2,w29,w3,w1,w4],[w54,w0,w2,w3,w1,w4,w25],[w54,w0,w3,w48,w1,w4],[w54,w0,w3,w1,w4,w28],[w168,w0,w2,w24,w3,w4],[w168,w0,w2,w3,w15,w4],[w168,w0,w2,w3,w1,w4,w25],[w131,w0,w2,w3,w1,w4,w25],[w19,w0,w2,w29,w3,w1,w4],[w121,w0,w2,w3,w1,w4,w28],[w121,w0,w2,w1,w4,w25],[w121,w2,w3,w191,w1,w4],[w52,w0,w2,w3,w1,w4,w28],[w52,w2,w3,w1,w4,w16],[w0,w132,w3,w48,w1,w4],[w0,w74,w2,w3,w15,w4],[w0,w74,w2,w3,w1,w4,w25],[w0,w8,w2,w3,w1,w4,w25],[w0,w8,w3,w1,w4,w28],[w0,w2,w22,w29,w3,w1,w4],[w0,w2,w24,w3,w48,w1,w4],[w0,w2,w24,w3,w15,w4],[w0,w2,w24,w3,w1,w4],[w0,w2,w24,w3,w1,w4,w28],[w0,w2,w24,w3,w1,w4,w25],[w0,w2,w24,w3,w26,w4],[w0,w2,w24,w3,w31,w4],[w0,w2,w24,w3,w144,w4],[w0,w2,w24,w48,w1,w4],[w0,w2,w24,w1,w4,w25],[w0,w2,w29,w3,w191,w1,w4],[w0,w2,w29,w3,w48,w1,w4],[w0,w2,w29,w3,w1,w26,w4],[w0,w2,w29,w3,w1,w31,w4],[w0,w2,w29,w3,w1,w4],[w0,w2,w29,w3,w1,w4,w16],[w0,w2,w29,w3,w1,w4,w28],[w0,w2,w29,w3,w1,w4,w25],[w0,w2,w29,w3,w1,w28],[w0,w2,w29,w3,w1,w25],[w0,w2,w29,w1,w4,w25],[w0,w2,w3,w48,w15,w1,w4],[w0,w2,w3,w48,w1,w4],[w0,w2,w3,w15,w1,w4],[w0,w2,w3,w15,w1,w4,w28],[w0,w2,w3,w15,w1,w4,w25],[w0,w2,w3,w15,w1,w28],[w0,w2,w3,w15,w1,w25],[w0,w2,w3,w15,w26,w4],[w0,w2,w3,w15,w4,w38],[w0,w2,w3,w1,w26,w4,w25],[w0,w2,w3,w1,w4,w28],[w0,w2,w3,w1,w4,w25],[w0,w22,w3,w48,w1,w4],[w0,w22,w3,w1,w4,w28],[w0,w3,w48,w1,w31,w4],[w0,w3,w1,w31,w4,w28],[0xeeee0000eeee,w0,w2,w3,w1,w4],[w21,0xaaaa0a0aaaaa0a0a,w0,w2,w3,w1,w4],[w21,w0,0xaaaafafaaaaafafa,w2,w3,w1,w4],[w21,w0,w294,w2,w3,w1,w4],[w21,w0,w2,w227,w3,w1,w4],[0xfafa0000fafa,w0,w2,w3,w1,w4],[w101,w0,w2,w3,w48,w1,w4],[w101,w0,w2,w3,w1,w4],[w78,0xaaaa00aaaaaa00aa,w0,w2,w3,w1,w4],[w78,w0,w2,w295,w3,w1,w4],[w272,w0,w2,w3,w1,w4],[0xffcc0000ffcc,w0,w2,w3,w1,w4],[0xfff00000fff0,w0,w2,w3,w1,w4],[w273,w0,w2,w3,w15,w1,w4],[w225,w0,w3,w15,w1,w4],[w225,w0,w3,w1,w4],[w125,w0,w2,w3,w1,w4],[w185,w0,w2,w3,w4],[w185,w0,w2,w3,w4,w28],[w126,w0,w2,w3,w1,w4,w25],[w126,w0,w2,w3,w4],[w126,w0,w2,w3,w4,w25],[0xa0aaaaa0a0aaaaa,w0,w2,w29,w3,w1,w4],[w72,w0,w2,w24,w3,w1,w4],[w72,w2,w24,w3,w1,w4],[w72,w2,w3,w1,w4],[0xc0ccccc0c0ccccc,w0,w2,w29,w3,w1,w4],[w164,w0,w24,w3,w1,w4],[w164,w0,w3,w1,w4],[w264,w0,w2,w3,w1,w4],[w276,w0,w2,w3,w1,w4],[w265,w0,w2,w3,w1,w4],[w266,w0,w2,w3,w1,w4],[0xf0f0a0a0f0f0a0a,w0,w2,w3,w1,w4],[w161,w0,w2,w3,w1,w4],[0xf0f0f000f0f0f00,w0,w2,w3,w1,w4],[w278,w0,w2,w3,w1,w4],[w86,w165,w0,w2,w3,w1,w4],[w86,w165,w2,w3,w1,w4],[w86,w0,w2,w188,w3,w1,w4],[w86,w0,w2,w3,w1,w4,w143],[w86,w163,w2,w3,w1,w4],[0x3030f0f03030f0f0,w0,w2,w3,w1,w4],[0x30f030f030f030f0,w0,w2,w3,w1,w4],[w77,0x8888aaaa8888aaaa,w0,w2,w3,w1,w4],[0x3333303033333030,w0,w2,w3,w1,w4],[0x33ff000033ff0000,w0,w2,w3,w1,w4],[0x3f3f00003f3f0000,w0,w2,w3,w1,w4],[w267,w0,w3,w1,w4],[0x4c4c4c4c4c4c4c4c,w0,w3,w1,w4],[0x5050f0f05050f0f0,w0,w2,w3,w1,w4],[0x5500ff005500ff00,w0,w2,w3,w1,w4],[w102,w2,w3,w1,w4],[w186,w2,w3,w1,w4],[w186,w2,w3,w1,w4,w28],[0x5f005f005f005f00,w0,w2,w3,w1,w4],[0x5f5f00005f5f0000,w0,w2,w3,w1,w4],[0x7070707070707070,w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpy : Zr true ZJ 6 Zhc := Zm (nl := 280) (nx := ZjR) (Zb ZbJ 2509 [0x52e272b2b7710b0b,0xe00e30e530ea132e,0x840e527220e41e51,0x2244333e21e40e38,0x1e20ea1e533120e3,0x43e3cd130e70e213,0xa111e91e36e0552e,0x30e133224b23e32e,0x577b9f550e43e366,0x1e43b44e36632e05,0x22c9f3226620e122,0x32ea20e52772e511,0x33e21e32ea45e21e,0x2e510e3d9f33ea22,0x55b336632e023322,0x2e36630e1330e22e,0xe44e56b331e02e2,0x23229b1626121233,0xb21e5228b3121e9f,0x33e911ea61ea0e20,0xf67741e9f9f1e91e,0x1620061540b3360a,0x1af61e20e70e0f0f,0x87f77f101f612426,0x31f2121f111f2882,0x6880b2af4333e033,0x4990b3af12b0b41f,0xfab71f70b61f51f4,0x5a1f91f20b5c7781,0x22e2b330e2b4af35,0xf332bbbcb2b22b1f,0x331e9550c75d1fc1,0x2e1f30b331e22b2b,0x302f2732f1f1e31e,0x35af31131e22b2b3,0x12f223db1e31e20e,0x2f122f61176af123,0xb3caebcb42f70b3,0xb2b52f761177af1,0x2baa0e2b0b0b110b,0x72f62fdbfb21e52e,0x1b111b1b0e32282f,0xe5440b0b9992f0b3,0xc0e24ca2f22b0e23,0x3a7f2b97f6e21c26,0xbb8af110bb7f4613,0x9af440b13b2f0b4c,0xf7e2f0b6c3d2fc2f,0x2b74e513316aafaa,0x7f73711e72e5332b,0x3ab1e3fbeb311e7c,0xf21e0f2f224e31c3,0xc246132baf33e203,0xf23e477990e50e22,0x32130e223f40e213,0x4e51e4611799caf3,0x7d7f710e722e50e4,0x76e51e933f4e95e0,0xaf470e51e2992c54,0xf43f331eaf16124d,0xe7f21faf1fc19253,0x8f54e07c192f7f0b,0x44cc1e8dd740bf40,0x4fcdc448c0e49cbc,0x91bf33128f718f34,0xe9ed0b2e1463fdc1,0xd26e04cc73f95e03,0xf9ab7c1183f9122f,0xf551e4ac1e98c493,0xc3fb3f33e01e0ba3,0xf71e52e053327d,0x7242e51e4d3f52e0,0x20f3222e0455210f,0x31e24e41e20e81e2,0x81e34e1b4225530f,0xe38830e1f3f3e3f,0x81e53e304faacb31,0xb238f97f136d6128,0x3132d6124232bf32,0x20e348f22ea4d14f,0x4d2ea1d3311e358f,0x540f261e832b332c,0x66bb1d0b0b86d115,0xe50e14e324f3382d,0x92e3250f268fa7f2,0x2e24e36113334f4e,0xe91e0315e30e22e3,0xe233435e20ea44f5,0x4f31b1b33bf15532,0x28d2e24422529915,0xbf11378f45e5fc1e,0x4e23e32ea64f28d4,0x5bf3131377f0e20b,0x4f0b4e42e9136163,0xe50e4990e00e0b7,0x70b4e40b660b2e14,0x4e34e01e40b0b0d7,0xbaa36bf3223e42e2,0x3226e3120e3db130,0x2993e40e288f9922,0x1e1224284f21e40e,0xb4430d0d333e44e3,0x331160f1b1b771e1,0x8f217bf119daa1e8,0x31a4f3ad194f6129,0xe14b4faa1638bf3,0xa2e0a43ea0e0a10b,0xd44339bf122e0c4f,0x44aaebad166bd119,0x61e2a8f1e00e4d4f,0x1e21e00e22e024e5,0x2e03e261e5e4f3e0,0x5f3f4f342e5000e2,0xf70f34552abf3310,0xbb8f0b1bbf182262,0x6cbf33613612c8f0,0x551ea0e22ea85fb1,0x4faa1e10e60b0baa,0xe282169d11310e50,0xf0e30e11e1bf0f12,0x3e23b0e52e01e424,0x55933140e5440e24,0x1f72e277114212f4,0x13a111b123131e73,0x22d8f280e34430b,0x8f23580f15f2420e,0x3e24b0e52290f22e,0x10b10b1e2a0f22e5,0x45b0b440ef8f60b6,0x5f12e20e09f3e27e,0xbf33278b313835f2,0xf3a19f4290f991cd,0x840e522c3f0b0b45,0x4e429f226d863d0e,0x224cb0f3355f9baa,0x40e375f1e865f0e8,0x3ebf0e42e3c0f30e,0xb0b880b0b226c3e,0x5f0e01e2a3f553e4,0x4c0f0e90e4990e08,0x2480f95f1e90e31e,0x99330e2b0fa5f2a2,0xec2e2a0f22fbf4e2,0x6133c1f391f0b0b4,0x3c5fb5f0cf11249b,0x1311610b1cf44231,0xe0d0b2e20e0b0e3,0x5f2721f3e5fd5f7a,0xe3ad306f220bf1ff,0x32cf16f8b77337c2,0x1e2e1f32e530ea2e,0x70e202f73e27aa33,0x223cf3280fcc130e,0x70d7e40e0b6e1994,0xe46b2422416120d7,0x28c13826f2e28e55,0x5581f2e236f34274,0x46f8b24e42e91e04,0x41e9447756f9990f,0x3e599dc1e5d0f4d5,0xe54cf0e520e5a0f,0xb2e439f1e82d845d,0xe45cf8dd0f5566f9,0xf2f1e25540e28871,0x9fd0f349fb0f1d22,0x671e1336cf769f45,0x43b70e46e32e42e1,0x30e70b221e33ea4e,0xe177474774b70e53,0x97cf7cf0e9666e30,0x61e323e90e176f0e,0x386f3e0111e92e36,0xe35b2e94e3c0f40e,0x6f30a6f1e01196f0,0x1e46b1e326e95e3b,0xb0e14e8553375e1,0xb0b0b60b0b2b2b0e,0x10e310b0b730e732,0x288338e022330b5e,0x110b1331b1b11633,0x96fc4f76f3324422,0xe213344f95f3373f,0xe455330b5e10e911,0x5e0447764f74e071,0x5e044334e455330b,0x6f1e2881e52e46e5,0x2e28e57e06b240c,0xb1162e2536f210fe,0xb440b775e51331b1,0xe584f46f566f14f0,0x5e9377f5f16fe022,0x46e35e0d6f30e03b,0x337b75d3ec557234,0xd7ec337706f16fe0,0x30e72e33ea4b37b5,0x22882b0e28cf1773,0x223d0e80e6f23d88,0x85f217f2007f2f6f,0xe21e50e23e565f0b,0xf1e055aa0b00fe61,0x2f0ba5fa1e522025,0x8e05b241e2332e2a,0x1e21e53e22e017f2,0x15f220b45f214fe0,0x9cf230e4337e11e4,0x1b11292f33e12773,0x2216f0e24e51331b,0xe1277223ce02e255,0x7223ce0b2f340e31,0x662be0e2f342e327,0x322443e32ea70ea2,0xe393f330ea230e1,0x1e41e2be033f56f7,0x33244331b1b112e2,0xe20b0e255f3e2442,0x327f1e52e32e1310,0x3737f79f551e337f,0xd3361323327f89f3,0x551e379f389f4e5c,0xbe0225e020b33be0,0xa110e31453e42772,0x771ea1771e92e30e,0xe4553325e1993399,0x1e54e42e35e11e54,0xfe12e282fa20efe0,0x61e4a0ba2e57e602,0xea772e50ea3311e,0x20e54e04e55e01e2,0xe4a6f6e186f02fe1,0x43d2f3c5f1e475f1,0x1e8377e5f0efe01e,0x7f1e96e32e0630e1,0xe20b0b64e201fe04,0x2112332113311e61,0xe463ea0e20b2264e,0xa0b1e42ea770b7]) ZaR ZjQ ZjS rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zhd : List (List Nat) := [[w268,w0,w2,w3,w1,w4],[w187,w0,w3,w1,w4],[w165,w2,w3,w1,w4],[w218,w0,w2,w3,w1,w4],[w218,w0,w2,w1,w4],[w230,w0,w2,w3,w1,w4],[w113,w2,w3,w1,w4],[w76,w0,w2,w3,w1,w4,w28],[w76,w2,w3,w1,w4],[w76,w2,w3,w1,w4,w28],[w0,0xaaff0000aaff0000,w2,w3,w1,w4],[w0,0xafaf0000afaf0000,w2,w3,w1,w4],[w0,w281,w2,w3,w1,w4],[w0,w269,w2,w3,w1,w4],[w0,0xc0c0f0f0c0c0f0f0,w2,w3,w1,w4],[w0,0xcc00ff00cc00ff00,w2,w3,w1,w4],[w0,w2,0xcccceeeecccceeee,w3,w1,w4],[w0,w2,w227,w3,w1,w4],[w0,w2,w295,w3,w1,w4],[w0,w2,0xcececececececece,w3,w1,w4],[w0,w2,0xcf00cf00cf00cf00,w3,w1,w4],[w0,w2,0xcfcccfcccfcccfcc,w3,w1,w4],[w0,w2,w188,w3,w1,w4],[w0,w2,w280,w3,w1,w4],[w0,w2,0xe0e0e0e0e0e0e0e0,w3,w1,w4],[w0,w2,w296,w3,w1,w4],[w0,w2,w133,w3,w1,w4],[w0,w2,w162,w3,w1,w4],[w0,w2,w24,w3,w83,w1,w4],[w0,w2,w219,w3,w1,w4],[w0,w2,w219,w1,w4],[w0,w2,w282,w3,w1,w4],[w0,w2,w106,w3,w1,w4],[w0,w2,w106,w1,w4],[w0,w2,0xf050f050f050f050,w3,w1,w4],[w0,w2,w283,w3,w1,w4],[w0,w2,0xf0c0f0c0f0c0f0c0,w3,w1,w4],[w0,w2,w29,w3,0xfafaaaaafafaaaaa,w1,w4],[w0,w2,w29,w3,w228,w1,w4],[w0,w2,w184,w3,w1,w4],[w0,w2,0xf0f03030f0f03030,w3,w1,w4],[w0,w2,0xf0f05050f0f05050,w3,w1,w4],[w0,w2,0xf0f0a0a0f0f0a0a0,w3,w1,w4],[w0,w2,0xf0f0c0c0f0f0c0c0,w3,w1,w4],[w0,w2,w32,w3,w1,w4],[w0,w2,w3,0xf0f0fafaf0f0fafa,w1,w4],[w0,w2,w3,0xf0f0fcfcf0f0fcfc,w1,w4],[w0,w2,w3,0xf0f0fff0f0f0fff0,w1,w4],[w0,w2,w3,w270,w1,w4],[w0,w2,w3,w142,w1,w4],[w0,w2,w3,w274,w1,w4],[w0,w2,w3,w181,w1,w4],[w0,w2,w3,0xf300f300f300f300,w4],[w0,w2,w3,w217,w1],[w0,w2,w3,w217,w1,w4],[w0,w2,w3,w224,w1,w4],[w0,w2,w3,w271,w1,w4],[w0,w2,w3,w105,w1,w4],[w0,w2,w3,w105,w4],[w0,w2,w3,0xf5f0f5f0f5f0f5f0,w1,w4],[w0,w2,w3,w229,w1,w4],[w0,w2,w3,w182,w1,w4],[w0,w2,w3,w286,w1,w4],[w0,w2,w3,0xfafa0000fafa0000,w1,w4],[w0,w2,w3,0xfafaf0f0fafaf0f0,w1,w4],[w0,w2,w3,0xfc00fc00fc00fc00,w1,w4],[w0,w2,w3,w83,w1,w4],[w0,w2,w3,0xfcf0fcf0fcf0fcf0,w1,w4],[w0,w2,w3,w297,w48,w1,w4],[w0,w2,w3,w297,w1,w4],[w0,w2,w3,w228,w1,w4],[w0,w2,w3,0xfcfcf0f0fcfcf0f0,w1,w4],[w0,w2,w3,w15,w1,w63,w4],[w0,w2,w3,w160,w1,w4],[w0,w2,w3,w141,w1,w4],[w0,w2,w3,w141,w4],[w0,w2,w3,w90,w1,w4],[w0,w2,w3,w90,w4],[w0,w2,w3,w90,w4,w28],[w0,w2,w3,w73,w1,w4],[w0,w2,w3,w73,w1,w4,w25],[w0,w2,w3,w73,w4],[w0,w2,w3,w73,w4,w25],[w0,w2,w3,w1,w221],[w0,w2,w3,w1,w221,w4],[w0,w2,w3,w1,w127],[w0,w2,w3,w1,w127,w4],[w0,w2,w3,w1,0xff550000ff550000,w4],[w0,w2,w3,w1,w130,w4],[w0,w2,w3,w1,w145,w4],[w0,w2,w3,w1,w63,w4],[w0,w2,w3,w1,w298,w4],[w0,w2,w3,w1,0xfff0f0f0fff0f0f0,w4],[w0,w2,w3,w1,w4,0xffff00aaffff00aa],[w0,w2,w3,w1,w4,w120],[w0,w2,w3,w1,w4,w183],[w0,w2,w3,w1,w4,0xffff0a0affff0a0a],[w0,w2,w3,w1,w4,w220],[w0,w2,w3,w1,w4,0xffff0f00ffff0f00],[w0,w2,w3,w1,w4,w143],[w0,w2,w3,w1,w4,w284],[w0,w2,w3,w1,w4,0xffff5050ffff5050],[w0,w2,w3,w1,w4,0xffff5500ffff5500],[w0,w2,w3,w1,w4,w166],[w0,w2,w3,w1,w4,0xffffa0a0ffffa0a0],[w0,w2,w3,w1,w4,0xffffc0c0ffffc0c0],[w0,w2,w3,w1,w4,0xffffcc00ffffcc00],[w0,w2,w3,w1,w4,0xfffff000fffff000],[w0,w2,w3,w1,w120],[w0,w2,w3,w1,w183],[w0,w2,w3,w1,w220],[w0,w2,w3,w285,w4],[w0,w2,w3,w222,w4],[w0,w2,w3,w223,w4],[w0,w2,w142,w1,w4],[w0,w2,w181,w1,w4],[w0,w2,w182,w1,w4],[w0,w287,w3,w1,w4],[w0,w296,w3,w1,w4],[w0,w162,w3,w1,w4],[w0,w24,w3,w83,w1,w4],[w0,w3,w83,w1,w4],[w0,w3,w15,w1,w63,w4],[w0,w3,w1,w63,w4],[w163,w2,w3,w1,w4],[w2,w24,w3,w167,w1,w4],[w2,w3,w167,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zpz : Zr true ZJ 6 Zhd := Zm (nl := 280) (nx := ZjR) (Zb ZbJ 1842 [0x20e13e255330b5e1,0x25f4f20efe04452f,0x2e01e3de61e4e4f2,0xce050530b32e5313,0x20b70f29e060baa,0x7214fe020b70f29e,0xefe085505f1e827,0xd31131e43c2f3b5f,0x1e300fe6057f133b,0x5f3770083f1b6f00,0x7726f377d5f3003,0x95e30e70e90e1bd3,0x32be1d6f1e967f1e,0x2ea7e11e583e2553,0xe0b11332e10e53e2,0xf1e40b0b27728e41,0x553322e124e10ba4,0xb3364442f2114e2,0x1e20e3772e54e30b,0xe35e6222e44e55e0,0x622f35e00e31b1b0,0x11e91e37992e3133,0x340e90e34e00e977,0x3e31e63e1b5e41e,0x2554e2be037726e,0x6e40e90e33e0630e,0xe313116160e3772,0x654f30e53e255331,0x1e32292e31313363,0x635e1990e31121e9,0x8e1b0b33772e56e3,0x721e92e3132e00e3,0x5331e21e1627e137,0x4e33e660f3e12e25,0x44f6f6e02e3132e0,0x7206fe031e4330e9,0xfe020b30f1e5227,0x78f1613e20b30f21,0x2330e24e50e31322,0x3e10b4e160b2e11e,0x8f2e527728e4ed0b,0xe1acf5e14543f0b1,0xccf0bbcf0bee4ed8,0x2ea0e62ea1e408f4,0xb2e10ba4aa7729e4,0x4dcf0b10e0b110b0,0xe045549f4427729e,0x3433772e56e35b33,0x116163310e26220b,0xb0e45e513fd7f313,0xfe003f55770b0e20,0xaa13e67744377202,0x662de07aa115e5a3,0x112e54e311336773,0x5e34ea7e2de00b33,0x7702fe0311224427,0x7223e31ea37721e4,0xe441f3de03442e57,0x1f3e7f04fe037721,0x1a2261237721e436,0x3f0e20b42420e313,0x420f4300fe08e23b,0xe57723e4335c321e,0xafe12e253212fe00,0xb32de14e4220c320,0x24e34ea8e20c3220,0x334433ecf20e3232,0x3de023f88f173311,0x2e63e037721e432f,0xe59e0fcf22e040f2,0x40f3e6e3f2e69e21,0xf1b321df321e34e6,0xf31e5221b3227e0d,0x31e5de02e2b1f548,0xe6f3f63772e560e5,0x3220b12120e31313,0x3c3206fe05e258f2,0x167762e8e01df233,0x37721e43b8f3e4be,0x6335e20e30b32be1,0x17722442e23e33e,0xe36e06e29e45b25e,0x37721e42e3432e42,0x1616337377202fe0,0x3e20e30b120e3131,0xe32292e3133694f3,0xe40e2de031121e91,0xc220e0cf0df37720,0x2b7f16120e42199b,0x7e522c7f51f22132,0x55e0921df27e02e2,0x1df55aa5de64e28e,0x223e0df1b721df41,0x27e02e2771e52277,0x1e04e29e5ac5e46b,0xe30077229955335,0xe5227722ac499f99,0x7f357fd4f32e2771,0xe30e70e947f30336,0xa59f226120e41e95,0xf322121a21df2322,0xe22e0df34e29e563,0xb4f33a7b33554551,0xe327722a711df2ea,0xdffd0df821df321,0x2e2771e52277220e,0x73221e31e0df33ea,0xfe077437b55330e,0x200fe02e20b10f21,0xfe18e20b10f220b3,0xdfa11df24e4fd08,0x1fd23e127e12e2ed,0xe271f28f220b320e,0xe15e40ea0b32be08,0xb32423e1b21df25,0x1e46b25e06e269f3,0xe05e40e30b3241e2,0xe29c1e41e33e0632,0x7e05e43b994e3431,0x3223e52e33ea4ce5,0x70baa9e04772e54b,0x53f77f7fde15e437,0x40e72e4dd743770b,0x70b7d770b00fe02e,0x2e40e72e400f7427,0x217720e3771333e6,0x37750f02fe033477,0x1331770ea7e43772,0x317766e27720e377,0x70e0b34f74f37713,0x70e1770e9770e537,0xe43770b798f6e10e,0x3ea9e14e4211df70,0x57e14e8311df70e8,0x112e63e264e2770e,0x3770b7c8f5e412e6,0x770e0b37713e65e4,0x43e37e1664770e53,0xe59e04e4511df30e,0x117723e43b4e2770,0x24b4e2770b0b2277,0xdf77801df0efe03e,0xb10fe01e4dd4ce0,0x12fe01e400f47d77,0x7f0efe01e437750f,0x338f0efe01e4a778,0x368f0efe01e43a1f,0x11df0efe01e43d1f,0xbfe01e43ad0df3f,0x2e4225c321e420f,0x3c321e8021df0dfe,0x321e8a8f0dfe02e2,0x31b1e91e3de62e25,0xe6959530b32e531b,0x1321e91e39e660f2,0xf203e272f3220021,0x1e529f207f2e6fa9,0x2233221e5993e244,0x2e033af0df0b330b,0x20b32e51e3201f02,0xf03e2bd0df320e92,0xf0dfdf0df239f2c6,0x5991e2bc21e48e56,0x3ef0dfbf0df2e033,0x8f2211f027f0df03,0x9f225322e3d3f44e,0xfe14432e29c0e99,0x1e830b30bce0cd0,0xe53e26827e0a9f20,0x19f206fe02288221,0x1e8d8f5e8220b]) ZaR ZjQ ZjS rfl (by decide +kernel)
set_option maxRecDepth 16384 in
def Zgx : List (List Nat) := (Zhc ++ Zhd)
set_option maxRecDepth 16384 in
lemma ZtB : Zr true ZJ 6 Zgx := (Zcn Zpy Zpz)
def ZtC := Zi Zgx
set_option maxRecDepth 16384 in
lemma ZtD : 347 = Zgx.length := rfl
set_option maxRecDepth 16384 in
def Zgy : List (List Nat) := [[w112,w0,w2,w3,w1,w4],[w189,w0,w2,w3,w1,w4],[w21,w0,w2,w3,w1,w4],[w78,w0,w2,w3,w1,w4],[w179,w0,w2,w3,w1,w4],[w55,w0,w2,w3,w1,w4],[w128,w0,w2,w3,w1,w4],[w129,w0,w2,w3,w1,w4],[w59,w0,w2,w3,w1,w4],[w190,w0,w2,w3,w1,w4],[w91,w0,w2,w3,w1,w4],[w65,w0,w2,w3,w1,w4],[w231,w0,w2,w3,w1,w4],[w86,w0,w2,w3,w1,w4],[w293,w0,w2,w3,w1,w4],[w77,w0,w2,w3,w1,w4],[w54,w0,w2,w3,w1,w4],[w292,w0,w2,w3,w1,w4],[w168,w0,w2,w3,w1,w4],[w131,w0,w2,w3,w1,w4],[w19,w0,w2,w3,w1,w4],[w121,w0,w2,w3,w1,w4],[w17,w0,w2,w3,w1,w4],[w52,w0,w2,w3,w1,w4],[w0,w132,w2,w3,w1,w4],[w0,w74,w2,w3,w1,w4],[w0,w8,w2,w3,w1,w4],[w0,w2,w22,w3,w1,w4],[w0,w2,w24,w3,w1,w4],[w0,w2,w29,w3,w1,w4],[w0,w2,w3,w191,w1,w4],[w0,w2,w3,w48,w1,w4],[w0,w2,w3,w15,w1,w4],[w0,w2,w3,w1,w26,w4],[w0,w2,w3,w1,w31,w4],[w0,w2,w3,w1,w144,w4],[w0,w2,w3,w1,w4,w16],[w0,w2,w3,w1,w4,w28],[w0,w2,w3,w1,w4,w25],[w0,w2,w3,w1,w4,w38]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtE : Zr true ZJ 7 Zgy := Zm (nl := 347) (nx := ZtC) (Zb ZbJ 1633 [0x6cf0e610e66bf3e6,0x6f51df41e62bf0e6,0x64e1b31dfa31df1e,0xdc772e0fcaa17cbe,0x18778ca77bca88cc,0x6f7e4f9f0e19afbe,0xc77ec1e49c10fe02,0x8f10b118f60b1e4a,0xfbb0b5bff7f10b60,0x45eb0b75f3b0b149,0xf67f4b7931df540b,0xda0f0b90fad50f80,0xb0f55d10f551d2dd,0xf553d00f0b20f77,0xf70f7fd730f54dc,0x73b0b8d0e5d0f0b6,0x8626d775bd7d9d4b,0xb29bf68f44638f1e,0x5cb2f11df5eb244d,0x854e0f4f5b2711df,0x54a2f007722e840f,0x2e511f24b2f71e45,0xd1e45b201f25e2f7,0x11df0e4021dfbe0c,0x41df0e4d41df3e42,0xa82f03fe05e65e87,0x61dfc9fce11e4a5d,0x1df4e40bfcaf1e12,0xf641df1e1c51dfe4,0xf9e471f02fe1541d,0xd2f4d42f52f4e4a1,0x4c3f00fe01e4c2f4,0xf1e4d51dff41df4e,0x1f13fe0341df441d,0x61f441f0b32f0b4d,0x1df321df02fe01e4,0x2e4e01df7bf1e436,0xf21e4b1f0ffe0f4f,0xbf3e6cd2e4226d72,0x61df41e61e10e68,0xe6a21df921df1e6,0x2e6c21df0e6051df,0xe633f6644f3e673f,0x388c4f3132e01e34,0x876f31d2d96f395f,0x1df2e4e4fae1840f,0x151df1e1e9f2e416,0xe1dcffcf1e1e51df,0x33d364fbe423f06f,0xbcf3446a1e8631e4,0x24c3c3f6b22e4fb3,0xa1e0d9f2cb3251df,0x3383f300a820e82e,0xf0e46b22432e4c6f,0x632e28d551f324d1,0x31c38cf3136a131a,0xf243424c367f8b31,0xea63f33a75f7b2bb,0x21e32a14f22ab3f2,0x241f322ac322d2f3,0x36f2bd7d9d8b37b2,0x6611664e1201f22,0x84f14fe06611667e,0x1fd0df1631e03ad3,0x62afbd0df11c61df,0x46c30e1e4f9b3dbf,0xdfed0df0c31af51e,0xb1e14bf5cfbb3351,0x30e1fc146f2e0330,0xf0b3132e423f119b,0x4530b30bc6f0e566,0xc3e4fb0e46c9e045,0xe4d6f10fe0db0e45,0xe0df1e1632e25321,0x21df30c326fab362,0x1e45c3ef0df31c37,0x22e033f5f4e1abf2,0x11ab33e40e311dc1,0xf70f306f224429c,0xf6e1411f2281f226,0xf8e4cf0df0e1821d,0xf8e1df0df0e1451d,0xe165f3e191f5e873,0x90fe6f17f4e485f6,0x1df8e86ae11e463f,0x44f7e1bf0df0e155,0xe11e8a0ba0b06fe0,0xf0e1fbf2e1561df5,0x1df3e83bf0e1b21d,0xf10fe0af0df0e165,0x825f225a5f21e8f6,0x1461dfd21dfce11e,0xfe1667e86af0af1e,0xe220f07f2de07c01,0x4ccf0e1e21df6e12,0x8e1eaf0e1751df8e,0x1f9e44e11e6114e6,0xfdaf4e61e4a80fac,0xe17e0df11e6661d,0x1df0e62cf60e80e6,0xe634f3e1ebf0e685,0xf5f115f1e055aa19,0x585aa0f0b45fa2e5,0x8662e86688669e08,0xe62e25a214fe0668,0x4cf11e6761df9cf4,0xe6baf0e6031df0e6,0x1f1e61e1acf60e80,0x46faa11e643f7e69,0xfa228822116f2e0,0xf8e403f0bfe12e2b,0x453f113cf0e1951d,0xcfe11e430b30bde,0x3e41e0df0e1331df,0x1fe43af0e1a51df,0xfe11e456f22521f2,0x40e0df0e1731df0c,0xf25e4f1f7e1f2f7e,0xb6f09fe12e230fe1,0xe1801df1e162f6e1,0x78f0e1faf8e879f0,0xe01e8350f302f3e8,0xfe61dfd61df88621,0x4f80b8829fa8f658,0xcc82f6f8812f0e8c,0x861df231dfecf0e0,0x6c299f39f44961df,0xf4466f0b422fa3f4,0xe42413f4d6f4424,0x2b51df23c293f6b2,0x20e4b4f4ad0df2eb,0x22d0f0b54f31f26b,0xf02fc1fb1f0e255f,0x48f1511df6217f84,0xe3f5595f94f0b126,0xb9f122bcc5f2282f,0x4f0b0c21e8f631df,0x6f2252ff3f5564fd,0xed3b0b06f2ece5f8,0x3f7b289f242423c2,0xb0bf0f47fa6f1e5d,0xfe034f5e11e27b23,0xe83dd394f1e86614,0x13e898f0e1f21df6,0x31162ea65f11b6f1,0x31153f0e1a1a3e06,0x1f1a4f449b03f39b,0x422fa3f113313447,0xdf9300f3d4f83f34,0xdf431dffb31e4131,0xf1c387fc8f2c3531,0x576f851e04a2f404,0x8857f1e8677f8865,0x155404f008c8225f,0xfa61dfa41df831df,0x45c297f88f44b61d,0x5f37f44c2f4456f,0xf5c41df53c281f24,0x2261f4455f24c2a7,0x2f5b236f25b5f27f,0xf5e1445b235f2e49,0x1df2e412f12fe033,0xfd5fe3fd8f2e131,0x1df2e457f1e4b3f1,0xdfee811e7f0e184,0xe4a4f3e00cf4e86f,0x1df2e424f1e474fc,0x3c0f3f3f19f2e441,0x44b8f0e4941df5e4,0x5493f3e4b4f1bfe0,0x7f0e4b41df5e4353,0x5f0dfe043fbe144d,0xf2e1a11df114f77c,0x5f1162f1166ae8a9,0xf17716f2e03315f8,0x16311cbf7af67f0d,0x4f441e31cfce0df1,0xab311f1f0e4a1f17,0xf86f34413fabf2f3,0xb32c31bf33fd77e5,0xb2f7705f37f4af3b,0x31dfe31dfc31df99,0xe1c7fb7f44db344d,0x96f3345fae6f33a0,0xa07f77aa5fad5faa,0x2f321f1e31a63136,0x3132c313377e1f34,0x332f354f31f3e0df,0x34b7f0f47fa6f51f,0x77b5f27f8bd3f38b,0xf31df041df72fe2f,0xfcb343141df241df,0xe04bed728f69f459,0xaf2e48af227721ef,0x492f5e435f445]) ZaR ZtB ZtD rfl (by decide +kernel)
def ZtF := Zi Zgy
set_option maxRecDepth 16384 in
lemma ZtG : 40 = Zgy.length := rfl
set_option maxRecDepth 16384 in
def Zgz : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtH : Zr true ZJ 8 Zgz := Zm (nl := 40) (nx := ZtF) (Zb ZbJ 40 [0x5ccb4ddc0cfb9cfc,0x2c3b7dcc3c7b1d7c,0x4c8b3d8c1cbb6dbc,0xdb9b8dec6c4b9dac,0xab6bad2deb5bbd5d]) ZaR ZtE ZtG rfl (by decide +kernel)
def Zzj := Zi Zgz
set_option maxRecDepth 16384 in
lemma Zzk : 1 = Zgz.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zsn : ZY true Zaa ZJ 9 := Zx Zae ZtH (by decide +kernel)

def stop_T : Nat := 3400129757445926604
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,10,14),(3,1,9),(4,14,30),(5,0,32)]
set_option maxHeartbeats 0 in
lemma stop_B : Zz stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma stop_s_0 : Zf true stop_R stop_T (17361641481138401520,9,[0,3,1,4,5],false) := Zo (w := 4) stop_B Zae Zsn (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List ZH := [(17361641481138401520,9,[0,3,1,4,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_Z_ok : ∀ p ∈ stop_Z, Zf true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact stop_s_0
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def stop_t : ZK := (stop_C.map (ZS true stop_Z),[],[[]],[2,3,6,7,9,10,11,13,15,18,19,22,23,25,26,27,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,45,47,48,49,50,51,53,56,57,58,59,61],[0,1,4,5,8,12,14,16,17,20,21,24,28,44,46,52,54,55,60,62,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_tp : ZI true stop_R stop_T stop_t := ZG (ZC stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4,8,64,128,512,1024,2048,8192,32768,262144,524288,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,1099511627776,2199023255552,4398046511104,8796093022208,35184372088832,140737488355328,281474976710656,562949953421312,1125899906842624,2251799813685248,9007199254740992,72057594037927936,144115188075855872,288230376151711744,576460752303423488,2305843009213693952]
def stop_QM : List Nat := [1,2,16,32,256,4096,16384,65536,131072,1048576,2097152,16777216,268435456,17592186044416,70368744177664,4503599627370496,18014398509481984,36028797018963968,1152921504606846976,4611686018427387904,9223372036854775808]
def stop_C16 := Zi stop_t.cuts
def stop_K16 := Zi (stop_t.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_cfg : ZM true stop_R stop_T stop_E stop_t 1 1 2097151 43 21 2097152 (ofL [4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257,35184388866056,281475110928448,2251800887427584,18014407099420672,144115256795365376,549756076032,4398048608257]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := ZD stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w0,w2,w3,w1,w4,w5]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_l_9 : Zr true stop_T 9 stop_d_9 := Zm (nl := 0) (nx := []) (Zb stop_P 2 [184288]) stop_cfg (Zt true stop_T 8) rfl rfl (by decide +kernel)
def stop_x_9 := Zi stop_d_9
set_option maxRecDepth 16384 in
lemma stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma stop_L : ZY true stop_R stop_T 10 := Zx stop_B stop_l_9 (by decide +kernel)

def Zbg : Nat := 3386195639074172670
def Zcg : List Nat := [0,1,2,3]
def Zso : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,4,12)]
set_option maxHeartbeats 0 in
lemma Zch : Zz Zbg Zcg Zso = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtI : Zf true Zcg Zbg (21845,3,[1,2,3],false) := Zo (w := 0) Zch Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtJ : Zf true Zcg Zbg (65280,3,[0,1,2],false) := Zo (w := 8) Zch Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkB : List ZH := [(21845,3,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrE : ∀ p ∈ ZkB, Zf true Zcg Zbg p := by
  intro p hp
  simp only [ZkB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact ZtI
  · exact ZtJ
set_option maxRecDepth 16384 in
def Zyl : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def Zic : ZK := (Zyl.map (ZS true ZkB),[],[[]],[1,2,3,4,5,6,7,9,10,11,13],[0,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZwX : ZI true Zcg Zbg Zic := ZG (ZC ZrE (by decide +kernel)) (by decide +kernel)
def ZwY : List Nat := [2,4,8,16,32,64,128,512,1024,2048,8192]
def ZwZ : List Nat := [1,256,4096,16384,32768]
def ZtK := Zi Zic.cuts
def ZtL := Zi (Zic.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjT : ZM true Zcg Zbg Zso Zic 2 2 31 11 5 32 1162219258676257 36028797018963967 ZwY ZwZ ZtK ZtL := ZD Zch ZwX (by decide +kernel)
set_option maxRecDepth 16384 in
def Zsp : List (List Nat) := [[3,0,2,1]]
set_option maxRecDepth 16384 in
def ZgA : List (List Nat) := [[w0,w2,w24,w3],[w2,w22,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtM : Zr true Zbg 3 ZgA := Zm (nl := 0) (nx := []) (Zb Zsp 0 []) ZjT (Zt true Zbg 2) rfl rfl (by decide +kernel)
def ZtN := Zi ZgA
set_option maxRecDepth 16384 in
lemma ZtO : 2 = ZgA.length := rfl
set_option maxRecDepth 16384 in
def ZgB : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtP : Zr true Zbg 4 ZgB := Zm (nl := 2) (nx := ZtN) (Zb Zsp 4 [12816]) ZjT ZtM ZtO rfl (by decide +kernel)
def Zzl := Zi ZgB
set_option maxRecDepth 16384 in
lemma Zzm : 1 = ZgB.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkC : ZY true Zcg Zbg 5 := Zx Zch ZtP (by decide +kernel)

def Zci : Nat := 12172289627275438316
def ZdO : List Nat := [0,1,2,3]
def Zsq : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
lemma ZdP : Zz Zci ZdO Zsq = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsr : List ZH := []
lemma ZrF : ∀ p ∈ Zsr, Zf true ZdO Zci p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zym : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zid : ZK := (Zym.map (ZS true Zsr),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxa : ZI true ZdO Zci Zid := ZG (ZC ZrF (by decide +kernel)) (by decide +kernel)
def Zxb : List Nat := [4,8,32,64,128,2048,8192,32768]
def Zxc : List Nat := [1,2,16,256,512,1024,4096,16384]
def ZtQ := Zi Zid.cuts
def ZtR := Zi (Zid.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtS : ZM true ZdO Zci Zsq Zid 0 0 255 8 8 256 72340172838076673 18446744073709551615 Zxb Zxc ZtQ ZtR := ZD ZdP Zxa (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyn : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgC : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtT : Zr true Zci 3 ZgC := Zm (nl := 0) (nx := []) (Zb Zyn 0 []) ZtS (Zt true Zci 2) rfl rfl (by decide +kernel)
def Zzn := Zi ZgC
set_option maxRecDepth 16384 in
lemma Zzo : 1 = ZgC.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZkD : ZY true ZdO Zci 4 := Zx ZdP ZtT (by decide +kernel)

def Zcj : Nat := 12460524401540771052
def ZdQ : List Nat := [0,1,2,3]
def Zss : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
lemma ZkE : Zz Zcj ZdQ Zss = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zst : List ZH := []
lemma ZrG : ∀ p ∈ Zst, Zf true ZdQ Zcj p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyo : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zie : ZK := (Zyo.map (ZS true Zst),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxd : ZI true ZdQ Zcj Zie := ZG (ZC ZrG (by decide +kernel)) (by decide +kernel)
def Zxe : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def Zxf : List Nat := [1,2,16,256,512,4096,16384]
def ZtU := Zi Zie.cuts
def ZtV := Zi (Zie.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtW : ZM true ZdQ Zcj Zss Zie 0 0 127 9 7 128 72624976668147841 9223372036854775807 Zxe Zxf ZtU ZtV := ZD ZkE Zxd (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyp : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgD : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZtX : Zr true Zcj 3 ZgD := Zm (nl := 0) (nx := []) (Zb Zyp 0 []) ZtW (Zt true Zcj 2) rfl rfl (by decide +kernel)
def Zzp := Zi ZgD
set_option maxRecDepth 16384 in
lemma Zzq : 1 = ZgD.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyq : ZY true ZdQ Zcj 4 := Zx ZkE ZtX (by decide +kernel)

def ZaX : Nat := 12154349995552468204
def ZbK : List Nat := [0,1,2,3,4]
def Zsu : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,18,26),(4,6,22)]
set_option maxHeartbeats 0 in
lemma ZcS : Zz ZaX ZbK Zsu = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZtY : Zf true ZbK ZaX (4278255360,4,[0,1,2,4],false) := Zo (w := 8) ZcS ZdP ZkD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZtZ : Zf true ZbK ZaX (16711935,4,[0,1,2,4],false) := Zo (w := 0) ZcS ZkE Zyq (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zua : Zf true ZbK ZaX (4294901760,4,[0,1,2,3],false) := Zo (w := 16) ZcS ZhZ Zsl (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkF : List ZH := [(4278255360,4,[0,1,2,4],false),(16711935,4,[0,1,2,4],false),(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrH : ∀ p ∈ ZkF, Zf true ZbK ZaX p := by
  intro p hp
  simp only [ZkF, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact ZtY
  · exact ZtZ
  · exact Zua
set_option maxRecDepth 16384 in
def Zyr : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def Zif : ZK := (Zyr.map (ZS true ZkF),[],[[]],[2,3,5,6,7,10,11,13,14,15,18,19,21,23,27,29,31],[0,1,4,8,9,12,16,17,20,22,24,25,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxg : ZI true ZbK ZaX Zif := ZG (ZC ZrH (by decide +kernel)) (by decide +kernel)
def Zxh : List Nat := [4,8,32,64,128,1024,2048,8192,16384,32768,262144,524288,2097152,8388608,134217728,536870912,2147483648]
def Zxi : List Nat := [1,2,16,256,512,4096,65536,131072,1048576,4194304,16777216,33554432,67108864,268435456,1073741824]
def Zub := Zi Zif.cuts
def Zuc := Zi (Zif.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZjU : ZM true ZbK ZaX Zsu Zif 3 3 32767 17 15 32768 (ofL [35185445863425,35185445863425,35185445863425,35185445863425,1]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) Zxh Zxi Zub Zuc := ZD ZcS Zxg (by decide +kernel)
set_option maxRecDepth 16384 in
def Zsv : List (List Nat) := [[1,0,2,3,4]]
set_option maxRecDepth 16384 in
def ZgE : List (List Nat) := [[w131,w0,w2,w3,w1],[w0,w8,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zud : Zr true ZaX 4 ZgE := Zm (nl := 0) (nx := []) (Zb Zsv 0 []) ZjU (Zt true ZaX 3) rfl rfl (by decide +kernel)
def Zue := Zi ZgE
set_option maxRecDepth 16384 in
lemma Zuf : 2 = ZgE.length := rfl
set_option maxRecDepth 16384 in
def ZgF : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zug : Zr true ZaX 5 ZgF := Zm (nl := 2) (nx := Zue) (Zb Zsv 12 [0x200124103201]) ZjU Zud Zuf rfl (by decide +kernel)
def Zzr := Zi ZgF
set_option maxRecDepth 16384 in
lemma Zzs : 1 = ZgF.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zys : ZY true ZbK ZaX 6 := Zx ZcS Zug (by decide +kernel)

def Zck : Nat := 9262356915991249034
def ZdR : List Nat := [0,1,2,3]
def Zsw : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZkG : Zz Zck ZdR Zsw = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def Zsx : List ZH := []
lemma ZrI : ∀ p ∈ Zsx, Zf true ZdR Zck p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyt : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zig : ZK := (Zyt.map (ZS true Zsx),[],[[]],[1,3,7,15],[0,2,4,5,6,8,9,10,11,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxj : ZI true ZdR Zck Zig := ZG (ZC ZrI (by decide +kernel)) (by decide +kernel)
def Zxk : List Nat := [2,8,128,32768]
def Zxl : List Nat := [1,4,16,32,64,256,512,1024,2048,4096,8192,16384]
def Zuh := Zi Zig.cuts
def Zui := Zi (Zig.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuj : ZM true ZdR Zck Zsw Zig 0 0 4095 4 12 4096 68736258049 281474976710655 Zxk Zxl Zuh Zui := ZD ZkG Zxj (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyu : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgG : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuk : Zr true Zck 3 ZgG := Zm (nl := 0) (nx := []) (Zb Zyu 0 []) Zuj (Zt true Zck 2) rfl rfl (by decide +kernel)
def Zzt := Zi ZgG
set_option maxRecDepth 16384 in
lemma Zzu : 1 = ZgG.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyv : ZY true ZdR Zck 4 := Zx ZkG Zuk (by decide +kernel)

def ZbL : Nat := 3092331279373970154
def ZcT : List Nat := [0,1,2,3]
def Zsy : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,6,14)]
set_option maxHeartbeats 0 in
lemma Zih : Zz ZbL ZcT Zsy = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zul : Zf true ZcT ZbL (61680,3,[0,1,3],false) := Zo (w := 4) Zih Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkH : List ZH := [(61680,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrJ : ∀ p ∈ ZkH, Zf true ZcT ZbL p := by
  intro p hp
  simp only [ZkH, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact Zul
set_option maxRecDepth 16384 in
def Zyw : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def Zii : ZK := (Zyw.map (ZS true ZkH),[],[[]],[1,3,5,6,7,9,11,13],[0,2,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxm : ZI true ZcT ZbL Zii := ZG (ZC ZrJ (by decide +kernel)) (by decide +kernel)
def Zxn : List Nat := [2,8,32,64,128,512,2048,8192]
def Zxo : List Nat := [1,4,16,256,1024,4096,16384,32768]
def Zum := Zi Zii.cuts
def Zun := Zi (Zii.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zuo : ZM true ZcT ZbL Zsy Zii 1 1 255 8 8 256 72340172838076673 18446744073709551615 Zxn Zxo Zum Zun := ZD Zih Zxm (by decide +kernel)
set_option maxRecDepth 16384 in
def Zyx : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgH : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zup : Zr true ZbL 3 ZgH := Zm (nl := 0) (nx := []) (Zb Zyx 1 [0]) Zuo (Zt true ZbL 2) rfl rfl (by decide +kernel)
def Zzv := Zi ZgH
set_option maxRecDepth 16384 in
lemma Zzw : 1 = ZgH.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zyy : ZY true ZcT ZbL 4 := Zx Zih Zup (by decide +kernel)

def Zcl : Nat := 646839366466537722
def ZdS : List Nat := [0,1,2,3]
def Zsz : List (Nat × Nat × Nat) := [(0,0,1),(1,9,11),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
lemma ZkI : Zz Zcl ZdS Zsz = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZsA : List ZH := []
lemma ZrK : ∀ p ∈ ZsA, Zf true ZdS Zcl p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def Zyz : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def Zij : ZK := (Zyz.map (ZS true ZsA),[],[[]],[1,3,4,5,6,7,11],[0,2,8,9,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxp : ZI true ZdS Zcl Zij := ZG (ZC ZrK (by decide +kernel)) (by decide +kernel)
def Zxq : List Nat := [2,8,16,32,64,128,2048]
def Zxr : List Nat := [1,4,256,512,1024,4096,8192,16384,32768]
def Zuq := Zi Zij.cuts
def Zur := Zi (Zij.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zus : ZM true ZdS Zcl Zsz Zij 0 0 511 7 9 512 18049651735527937 9223372036854775807 Zxq Zxr Zuq Zur := ZD ZkI Zxp (by decide +kernel)
set_option maxRecDepth 16384 in
def ZyA : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def ZgI : List (List Nat) := [[w0,w2,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zut : Zr true Zcl 3 ZgI := Zm (nl := 0) (nx := []) (Zb ZyA 0 []) Zus (Zt true Zcl 2) rfl rfl (by decide +kernel)
def Zzx := Zi ZgI
set_option maxRecDepth 16384 in
lemma Zzy : 1 = ZgI.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyB : ZY true ZdS Zcl 4 := Zx ZkI Zut (by decide +kernel)

def Zao : Nat := 3092565492530610158
def ZaL : List Nat := [0,1,2,3,4]
def ZsB : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,18,22),(3,0,8),(4,2,18)]
set_option maxHeartbeats 0 in
lemma Zbh : Zz Zao ZaL ZsB = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zuu : Zf true ZaL Zao (3435973836,4,[4,3,2,0],true) := Zo (w := 2) Zbh ZkG Zyv (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuv : Zf true ZaL Zao (4294901760,4,[0,1,2,3],false) := Zo (w := 16) Zbh Zih Zyy (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuw : Zf true ZaL Zao (1431655765,4,[1,2,3,4],false) := Zo (w := 0) Zbh ZkI ZyB (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zux : Zf true ZaL Zao (4042260480,3,[0,1,3],false) := Zo (w := 20) Zbh Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuy : Zf true ZaL Zao (1347440720,3,[1,3,4],false) := Zo (w := 4) Zbh Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zuz : Zf true ZaL Zao (4042322160,5,[0,1,3,4],false) := Zo (w := 4) Zbh Zch ZkC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuA : Zf true ZaL Zao (3435921408,3,[0,2,3],false) := Zo (w := 18) Zbh Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkJ : List ZH := [(3435973836,4,[4,3,2,0],true),(4294901760,4,[0,1,2,3],false),(1431655765,4,[1,2,3,4],false),(4042260480,3,[0,1,3],false),(1347440720,3,[1,3,4],false),(4042322160,5,[0,1,3,4],false),(3435921408,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrL : ∀ p ∈ ZkJ, Zf true ZaL Zao p := by
  intro p hp
  simp only [ZkJ, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zuu
  · exact Zuv
  · exact Zuw
  · exact Zux
  · exact Zuy
  · exact Zuz
  · exact ZuA
set_option maxRecDepth 16384 in
def ZyC : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(5,[(0,2,3)])]
set_option maxRecDepth 16384 in
def Zik : ZK := (ZyC.map (ZS true ZkJ),[],[[]],[1,2,3,5,6,7,8,9,10,11,12,13,14,15,17,19,21,22,23,25,27,29],[0,4,16,18,20,24,26,28,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxs : ZI true ZaL Zao Zik := ZG (ZC ZrL (by decide +kernel)) (by decide +kernel)
def Zxt : List Nat := [2,4,8,32,64,128,256,512,1024,2048,4096,8192,16384,32768,131072,524288,2097152,4194304,8388608,33554432,134217728,536870912]
def Zxu : List Nat := [1,16,65536,262144,1048576,16777216,67108864,268435456,1073741824,2147483648]
def ZuB := Zi Zik.cuts
def ZuC := Zi (Zik.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZgJ : ZM true ZaL Zao ZsB Zik 8 8 1023 22 10 1024 (ofL [1127000493261825,1127000493261825,1127000493261825,1074791425]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) Zxt Zxu ZuB ZuC := ZD Zbh Zxs (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkK : List (List Nat) := [[5,6,3,0,1,4,8,9,10,2,12,13,14,11,7,17],[15,16]]
set_option maxRecDepth 16384 in
def ZgK : List (List Nat) := [[w55,w0,w132,w1,w4],[w54,w0,w132,w1,w4],[w131,w0,w2,w29,w1],[0x2a2a2a2a2a2a2a2a,w132,w2,w1,w4],[w187,w0,w3,w1,w4],[w230,w0,w2,w1,w4],[w132,w2,0xeaeaeaeaeaeaeaea,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuD : Zr true Zao 4 ZgK := Zm (nl := 0) (nx := []) (Zb ZkK 0 []) ZgJ (Zt true Zao 3) rfl rfl (by decide +kernel)
def ZuE := Zi ZgK
set_option maxRecDepth 16384 in
lemma ZuF : 7 = ZgK.length := rfl
set_option maxRecDepth 16384 in
def ZgL : List (List Nat) := [[w55,w0,w2,w3,w1,w4],[w129,w0,w2,w3,w1,w4],[w54,w0,w2,w3,w1,w4],[w168,w0,w2,w3,w1,w4],[w131,w0,w2,w3,w1,w4],[w0,w132,w2,w1,w4],[w0,w74,w2,w3,w1,w4],[w0,w2,w29,w1,w4],[w0,w2,w3,w15,w1,w4],[w0,w2,w3,w1,w26,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuG : Zr true Zao 5 ZgL := Zm (nl := 7) (nx := ZuE) (Zb ZkK 25 [0x22732b1b80b2a376,0x3b2211842260e1]) ZgJ ZuD ZuF rfl (by decide +kernel)
def ZuH := Zi ZgL
set_option maxRecDepth 16384 in
lemma ZuI : 10 = ZgL.length := rfl
set_option maxRecDepth 16384 in
def ZgM : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuJ : Zr true Zao 6 ZgM := Zm (nl := 10) (nx := ZuH) (Zb ZkK 31 [0xa4492b94b2e58339,0x2e02e1631b1e00b0,0x7446b1e05b]) ZgJ ZuG ZuI rfl (by decide +kernel)
def Zzz := Zi ZgM
set_option maxRecDepth 16384 in
lemma ZzA : 1 = ZgM.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyD : ZY true ZaL Zao 7 := Zx Zbh ZuJ (by decide +kernel)

def Zam : Nat := 790663175404584952
def ZaM : List Nat := [0,1,2,3,4]
def ZsC : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,0,8),(4,8,24)]
set_option maxHeartbeats 0 in
lemma Zbi : Zz Zam ZaM ZsC = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZuK : Zf true ZaM Zam (4294901760,5,[0,1,2,3],false) := Zo (w := 16) Zbi Zjb Zwl (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuL : Zf true ZaM Zam (858993459,5,[0,2,3,4],false) := Zo (w := 0) Zbi ZiV ZvQ (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuM : Zf true ZaM Zam (2863311530,5,[1,2,3,4],false) := Zo (w := 1) Zbi ZiZ Zwe (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuN : Zf true ZaM Zam (286331153,3,[2,3,4],false) := Zo (w := 0) Zbi Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuO : Zf true ZaM Zam (1145324612,3,[2,3,4],false) := Zo (w := 2) Zbi Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuP : Zf true ZaM Zam (252645135,4,[0,3,1,4],false) := Zo (w := 0) Zbi ZdP ZkD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZuQ : Zf true ZaM Zam (3435973836,5,[0,2,3,4],false) := Zo (w := 2) Zbi Zch ZkC (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def ZkL : List ZH := [(4294901760,5,[0,1,2,3],false),(858993459,5,[0,2,3,4],false),(2863311530,5,[1,2,3,4],false),(286331153,3,[2,3,4],false),(1145324612,3,[2,3,4],false),(252645135,4,[0,3,1,4],false),(3435973836,5,[0,2,3,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrM : ∀ p ∈ ZkL, Zf true ZaM Zam p := by
  intro p hp
  simp only [ZkL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ZuK
  · exact ZuL
  · exact ZuM
  · exact ZuN
  · exact ZuO
  · exact ZuP
  · exact ZuQ
set_option maxRecDepth 16384 in
def ZyE : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,1)]),(0,[(2,0,2)]),(0,[]),(1,[]),(2,[]),(1,[(2,0,1)]),(3,[]),(4,[]),(5,[]),(6,[]),(1,[(0,2,3)]),(2,[(0,2,3)]),(6,[(0,2,3)])]
set_option maxRecDepth 16384 in
def Zil : ZK := (ZyE.map (ZS true ZkL),[],[[]],[3,4,5,6,7,8,9,10,11,12,13,14,15,19,20,21,22,23,25,27],[0,1,2,16,17,18,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zxv : ZI true ZaM Zam Zil := ZG (ZC ZrM (by decide +kernel)) (by decide +kernel)
def Zxw : List Nat := [8,16,32,64,128,256,512,1024,2048,4096,8192,16384,32768,524288,1048576,2097152,4194304,8388608,33554432,134217728]
def Zxx : List Nat := [1,2,4,65536,131072,262144,16777216,67108864,268435456,536870912,1073741824,2147483648]
def ZuR := Zi Zil.cuts
def ZuS := Zi (Zil.kws.map Zy)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZcU : ZM true ZaM Zam ZsC Zil 13 13 4095 20 12 4096 (ofL [281543712968705,281543712968705,281543712968705,281543712968705]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) Zxw Zxx ZuR ZuS := ZD Zbi Zxv (by decide +kernel)
set_option maxRecDepth 16384 in
def Zim : List (List Nat) := [[4,3,2,13,7,9,6,14,8,15,11,12,10,16,5,0],[1,17]]
set_option maxRecDepth 16384 in
def ZgN : List (List Nat) := [[w59,w2,w15,w144]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuT : Zr true Zam 3 ZgN := Zm (nl := 0) (nx := []) (Zb Zim 0 []) ZcU (Zt true Zam 2) rfl rfl (by decide +kernel)
def ZuU := Zi ZgN
set_option maxRecDepth 16384 in
lemma ZuV : 1 = ZgN.length := rfl
set_option maxRecDepth 16384 in
def ZgO : List (List Nat) := [[w59,w2,w3,w15,w1],[w59,w2,w1,w144,w4],[w91,w0,w2,w3,w15],[w0,w2,w3,w15,w144],[w0,w2,w3,w1,w298]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuW : Zr true Zam 4 ZgO := Zm (nl := 1) (nx := ZuU) (Zb Zim 2 [227]) ZcU ZuT ZuV rfl (by decide +kernel)
def ZuX := Zi ZgO
set_option maxRecDepth 16384 in
lemma ZuY : 5 = ZgO.length := rfl
set_option maxRecDepth 16384 in
def ZgP : List (List Nat) := [[w59,w2,w3,w1,w4],[w91,w0,w2,w3,w1,w4],[w0,w2,w3,w15,w1],[w0,w2,w3,w1,w144,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZuZ : Zr true Zam 5 ZgP := Zm (nl := 5) (nx := ZuX) (Zb Zim 34 [0xb3873b43b0e400e6,0x1b0b1b0b30ea9145,0x2b1474b4b92b1b0b,619]) ZcU ZuW ZuY rfl (by decide +kernel)
def Zva := Zi ZgP
set_option maxRecDepth 16384 in
lemma Zvb : 4 = ZgP.length := rfl
set_option maxRecDepth 16384 in
def ZgQ : List (List Nat) := [[w0,w2,w3,w1,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zvc : Zr true Zam 6 ZgQ := Zm (nl := 4) (nx := Zva) (Zb Zim 22 [0x1551e11e56e037e0,0x1e292e2782b83e]) ZcU ZuZ Zvb rfl (by decide +kernel)
def ZzB := Zi ZgQ
set_option maxRecDepth 16384 in
lemma ZzC : 1 = ZgQ.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZyF : ZY true ZaM Zam 7 := Zx Zbi Zvc (by decide +kernel)

def Ze : Nat := 15046614316263625011
set_option maxHeartbeats 0 in
lemma ZjV : Ze < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
lemma ZjW : ZaK Ze stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma Zvd : Zf true stop_R stop_T (17361641481138401520,9,[0,3,1,4,5],false) := Zo (w := 4) stop_B Zae Zsn (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zve : Zf true stop_R stop_T (5787213827046133840,5,[1,4,3,5],false) := Zo (w := 4) stop_B ZcR Zsi (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvf : Zf true stop_R stop_T (45035996284190720,3,[1,5],false) := Zo (w := 21) stop_B Zdo ZiT (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvg : Zf true stop_R stop_T (52982716575792,3,[0,5,3],false) := Zo (w := 4) stop_B Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvh : Zf true stop_R stop_T (4629771061636907072,3,[5,3,4],true) := Zo (w := 6) stop_B Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvi : Zf true stop_R stop_T (23925373025976320,3,[1,5,2],false) := Zo (w := 16) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvj : Zf true stop_R stop_T (13835269164735971328,3,[0,4,5],false) := Zo (w := 14) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvk : Zf true stop_R stop_T (6124895494649937920,3,[1,5,2],false) := Zo (w := 24) stop_B Zak Zan (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvl : Zf true stop_R stop_T (18374686483949813760,5,[0,1,5,2],false) := Zo (w := 24) stop_B Zch ZkC (by decide +kernel)
set_option maxHeartbeats 0 in
lemma Zvm : Zf true stop_R stop_T (3689348814741910323,6,[0,5,3,4,2],false) := Zo (w := 0) stop_B ZcS Zys (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrN : Zf true stop_R stop_T (18374966859414961920,7,[0,1,4,5,2],false) := Zo (w := 8) stop_B Zbh ZyD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrO : Zf true stop_R stop_T (18446462603027742720,7,[0,3,1,5,2],false) := Zo (w := 16) stop_B Zbi ZyF (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrP : Zf true stop_R stop_T (17361641477096079360,4,[4,1,3,0],true) := Zo (w := 36) stop_B Zku Zwy (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrQ : Zf true stop_R stop_T (3689292520605548544,4,[0,5,3,2],false) := Zo (w := 16) stop_B ZdP ZkD (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrR : Zf true stop_R stop_T (61680,3,[0,1,3],false) := Zo (w := 4) stop_B Zcc Zds (by decide +kernel)
set_option maxHeartbeats 0 in
lemma ZrS : Zf true stop_R stop_T (17293822573129236480,3,[0,1,5],false) := Zo (w := 28) stop_B Zak Zan (by decide +kernel)
set_option maxRecDepth 16384 in
def ZkM : List ZH := [(17361641481138401520,9,[0,3,1,4,5],false),(5787213827046133840,5,[1,4,3,5],false),(45035996284190720,3,[1,5],false),(52982716575792,3,[0,5,3],false),(4629771061636907072,3,[5,3,4],true),(23925373025976320,3,[1,5,2],false),(13835269164735971328,3,[0,4,5],false),(6124895494649937920,3,[1,5,2],false),(18374686483949813760,5,[0,1,5,2],false),(3689348814741910323,6,[0,5,3,4,2],false),(18374966859414961920,7,[0,1,4,5,2],false),(18446462603027742720,7,[0,3,1,5,2],false),(17361641477096079360,4,[4,1,3,0],true),(3689292520605548544,4,[0,5,3,2],false),(61680,3,[0,1,3],false),(17293822573129236480,3,[0,1,5],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma ZrT : ∀ p ∈ ZkM, Zf true stop_R stop_T p := by
  intro p hp
  simp only [ZkM, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Zvd
  · exact Zve
  · exact Zvf
  · exact Zvg
  · exact Zvh
  · exact Zvi
  · exact Zvj
  · exact Zvk
  · exact Zvl
  · exact Zvm
  · exact ZrN
  · exact ZrO
  · exact ZrP
  · exact ZrQ
  · exact ZrR
  · exact ZrS
set_option maxRecDepth 16384 in
def ZyG : List (Nat × List (Nat × Nat × Nat)) := [(0,[(0,0,2)]),(1,[]),(2,[]),(3,[]),(0,[(1,2,4)]),(4,[]),(0,[(0,0,2),(1,1,5),(1,4,6)]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(0,[(0,0,2),(1,1,5)]),(11,[]),(0,[(1,2,4),(0,0,2)]),(12,[]),(0,[(0,0,2),(1,4,5)]),(0,[(0,0,2),(1,0,2)]),(13,[]),(11,[(1,2,3)]),(11,[(1,2,3),(0,4,5)]),(0,[(0,0,2),(1,1,4)]),(0,[(1,0,2)]),(0,[(1,2,4),(0,2,3),(1,0,6)]),(0,[(0,2,3),(1,0,5)]),(0,[(0,3,4),(0,2,3),(1,0,6)]),(14,[]),(0,[(0,2,4),(0,0,1),(1,2,6)]),(0,[(0,0,1),(1,2,5)]),(0,[(0,2,4),(1,0,2)]),(10,[(0,1,3)]),(0,[(0,0,4),(1,2,5)]),(0,[(1,0,2),(0,4,5)]),(0,[]),(0,[(0,0,1),(0,2,4),(1,5,6)]),(0,[(0,0,1)]),(0,[(0,0,1),(1,4,5)]),(10,[(1,0,3)]),(0,[(0,2,4),(0,0,1),(1,4,6)]),(8,[(1,0,1)]),(10,[(0,1,2)]),(0,[(0,0,1),(0,2,4)]),(0,[(1,0,1)]),(0,[(1,0,1),(0,2,5)]),(0,[(0,2,4),(1,0,1)]),(0,[(1,0,1),(0,4,5)]),(0,[(0,0,3)]),(0,[(1,0,3)]),(0,[(0,2,3),(1,0,3)]),(0,[(1,0,3),(0,2,3),(1,1,6)]),(0,[(1,0,3),(0,2,3),(0,4,6)]),(11,[(3,2,3)]),(0,[(0,2,3),(1,0,3),(1,2,4)]),(0,[(0,0,1),(1,2,4),(0,3,6)]),(0,[(1,2,4),(1,0,3),(0,2,6)]),(0,[(1,0,3),(0,2,5)]),(0,[(0,2,4),(1,0,3)]),(0,[(1,0,3),(1,2,4)]),(9,[(0,1,4)]),(0,[(0,3,4),(1,0,3),(1,2,4)]),(0,[(1,0,3),(1,2,4),(0,3,6)]),(0,[(1,2,4),(1,0,3),(0,4,6)]),(0,[(1,0,3),(1,2,4),(0,5,6)]),(0,[(0,3,4),(1,0,3)]),(0,[(0,3,4),(1,0,3),(1,1,5)]),(0,[(1,0,3),(0,4,5)]),(0,[(0,0,4)]),(0,[(0,0,4),(1,1,5)]),(0,[(0,0,4),(1,0,4)]),(0,[(0,0,4),(1,1,4)]),(0,[(1,0,4)]),(0,[(0,2,4),(1,0,4)]),(0,[(1,0,4),(0,2,5)]),(0,[(0,1,2)]),(0,[(0,1,2),(1,4,5),(0,3,6)]),(0,[(0,1,2),(1,4,5)]),(0,[(0,1,2),(1,1,2)]),(0,[(1,1,2)]),(0,[(0,2,3),(1,1,2)]),(0,[(0,2,4),(1,1,2)]),(0,[(0,1,4),(1,2,5)]),(0,[(1,1,2),(0,3,5)]),(0,[(1,1,2),(0,4,5)]),(0,[(1,1,2),(0,3,4)]),(0,[(0,2,3),(1,1,5),(1,0,5)]),(10,[(0,1,2),(1,0,5)]),(0,[(0,2,3)]),(0,[(0,2,3),(1,1,5)]),(0,[(0,2,3),(0,4,5)]),(0,[(1,2,4),(0,2,3)]),(0,[(1,2,4),(0,2,3),(0,3,4)]),(0,[(0,2,3),(1,4,5)]),(0,[(1,2,4),(0,3,5)]),(0,[(1,2,3),(0,2,3)]),(0,[(1,2,4),(0,3,4),(0,2,3),(2,5,7)]),(0,[(0,2,3),(1,2,4),(3,5,6)]),(0,[(0,2,3),(1,2,4),(3,3,6)]),(15,[]),(0,[(0,2,3),(1,2,4),(0,3,4),(2,6,7)]),(0,[(0,2,3),(1,1,3)]),(0,[(0,2,3),(1,1,4),(0,0,6)]),(0,[(0,2,3),(1,1,4)]),(0,[(0,2,3),(0,3,4)]),(0,[(0,2,3),(0,3,4),(1,1,6)]),(0,[(1,2,3)]),(0,[(0,3,4),(1,2,5)]),(0,[(1,2,3),(0,4,5)]),(0,[(0,2,4),(1,0,5)]),(0,[(0,2,4)]),(0,[(0,2,4),(1,1,5)]),(0,[(0,2,4),(1,2,4)]),(0,[(0,2,4),(1,2,4),(3,3,6)]),(0,[(0,2,4),(1,1,3),(0,0,6)]),(0,[(0,2,4),(1,1,3)]),(0,[(0,2,4),(1,1,4),(0,0,6)]),(0,[(0,2,4),(1,1,4)]),(0,[(0,3,4),(1,2,4)]),(0,[(1,2,4),(3,3,5),(0,3,4)]),(0,[(1,2,4),(3,3,5)]),(0,[(0,1,4),(1,2,4)]),(0,[(0,1,3),(1,2,4)]),(0,[(0,1,4),(1,2,4),(3,5,6)]),(0,[(1,2,4),(0,3,4),(2,5,6)]),(0,[(1,2,4),(0,3,5),(1,0,6)]),(0,[(1,2,4),(0,3,5),(1,1,6)]),(0,[(1,2,4),(0,3,5),(3,3,5)]),(0,[(1,2,4),(3,1,5)]),(0,[(0,1,3)]),(0,[(0,1,3),(1,2,5)]),(0,[(0,1,3),(1,4,5)]),(0,[(0,1,3),(0,3,4)]),(0,[(1,1,3),(0,0,5)]),(0,[(1,1,3)]),(0,[(1,1,3),(0,2,5)]),(10,[(0,3,4)]),(0,[(1,1,3),(0,4,5)]),(0,[(0,1,4)]),(0,[(0,1,4),(1,1,4)]),(0,[(1,1,4)]),(0,[(1,1,4),(0,0,5)]),(0,[(0,3,4),(1,1,4),(0,0,6)]),(0,[(1,1,4),(0,2,5)]),(0,[(0,0,1),(1,1,4),(0,3,6)]),(0,[(0,3,4),(1,1,4)]),(10,[(0,2,4)]),(10,[(0,2,4),(3,0,4)]),(0,[(1,1,4),(0,3,5)]),(0,[(0,3,4)]),(0,[(0,3,4),(1,1,5),(0,0,6)]),(0,[(0,3,4),(1,1,5)]),(0,[(0,3,4),(1,3,4)]),(0,[(1,3,4)]),(0,[(1,3,4),(0,2,5)])]
set_option maxRecDepth 16384 in
def Zdt : List ZP := ZyG.map (ZS true ZkM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
lemma Zdc : ∀ x ∈ Zdt, ZbM true stop_R stop_T x := ZC ZrT (by decide +kernel)
set_option maxRecDepth 16384 in
def ZpA : List Nat := []
set_option maxRecDepth 16384 in
def ZpB : List Nat := [7921792,3989632,3431796,3458958,3458446,3494862,3989888,11979008,2392448,3429812,3428852,3495348,14108672,15725388,15721292,14106752,16238592,12503040,2654785,5824640,16238478,11978752,14075904,1630856,2941056,10930176,13595468,14109696,15459148,15459278,2679172,12511360,3989633,6118772,12511630,7691636,2363584,2365504,7718798,3990144,3430772,7689652,3497332,7685556,6626676,12511616,12549492,8355188,3524494,12511668,7861198,7718286,14108046,3465856,6653838,1858932,10452340,3990156,15460236,15460238,15722380,13598068,11531084,11265932,9403764,15725518,2679168,15692750,11531214,11265934,13329812,3990932,12509312,2680212,16173056,16246670,8046592,10519105,1892480,1892481,14778945,12681793,10143744,12512108,3989892,12510158,2417028,791112,3465604,9653264,13595077,844164,9720270,13980494,14107792,7689716,16240128,6849089,6914625,3990152,16240152,13595086,15692238,13595598,11979020,3989908,16239988,12576654,6652480,8382350,12511660,16219508,6623808,2392192,3989889,12509761,12509377,5050561,16216257,12650496,12511118,12511232,8351937,8243086,8388737,10176512,12648576,3989697,11853952,11977280,16237120,9880128,16249806,9881600,9915408,3590144,11976832,1893000,1892740,3989640,14109712]
set_option maxRecDepth 16384 in
def Zg : List (List Nat) := [[2,5,3,1,8,27,10,11,1048705,16,5042,4336,5135,4,3811,20],[9,4433,0,12,1048706,4319,1866,4305,1476,1857,987,1048703,5081,1052,3718,1773],[19,7,3807,4526,1788,894,957,5052,4595,1048707,4528,14,1477,4514,2068,1975],[5057,3879,1507,4659,1384,1028,4624,959,1048702,4632,4340,4243,4600,1400,1051,1409],[4226,1019,4953,4331,5089,3714,1048708,4629,3848,3862,595,1881,864,4435,1764,117],[1022,5086,1247,1499,4498,4069,91,2500,1469,1021,3354,3937,4606,93,1048713,500],[929,4212,1048701,4607,530,90,1611,2011,59,5116,40,571,31,3929,3350,4421],[1048709,3816,928,4958,1217,935,1404,2516,5072,1048710,4057,4071,3976,1858,1981,4522],[1383,4612,1997,3946,4941,1048715,1154,3723,1048727,1048700,2423,1048712,5083,5034,4321,24],[5071,2027,41,1048717,1424,1861,1401,1595,5018,1873,1124,958,1048720,1048699,1540,1918],[3844,1048718,4320,1048711,1042,4594,38,4955,1904,1934,1414,98,1048714,1048719,1048721,2043],[1048697,1048698,4621,5064,1048696,3874,4356,1048704,1048723,1048716,5048,4825,1048690,3741,4626,790],[1416,4678,21,898,2407,1888,1048724,52,4332,1048733,3472,1048695,1048726,4615,4449,1288],[3784,1048694,409,1406,4860,4238,1048725,1048729,1048734,1048670,4625,3480,565,4065,1048732,150],[5051,3853,1303,1048741,3864,120,5063,3808,1376,1048750,1048737,4596,3863,1048689,119,5082],[1195,1765,321,1048743,1048746,4041,4577,5126,5069,54,1048722,1048739,1020,1048728,1050,1048758],[1736,1780,2454,1048730,1048691,1048738,1048766,1048731,594,4633,1554]]
set_option maxHeartbeats 0 in
lemma Zvn : ZcN Ze ZpA = true := by decide +kernel
lemma capStep {D D' : List Zh} (hD : Zc Ze D) (hs : List Nat) (h : ZdL Ze Zdt D ZpB ZpA D' hs = true) : Zc Ze D' := ZiQ ZjV ZjW Zdc hD Zvn D' hs h
lemma capStepP (CP : List Nat) (hH : ZcN Ze CP = true) {D D' : List Zh} (hD : Zc Ze D) (hs : List Nat) (h : ZdL Ze Zdt D ZpB CP D' hs = true) : Zc Ze D' := ZiQ ZjV ZjW Zdc hD hH D' hs h
set_option maxRecDepth 16384 in
def Zd : List (List Nat) := [[w0,w1,w5,w2,w3,w4,w6,w7,w8,w9,w10,w11,w12,w13,w14,w16],[w17,w18,w20,w19,w23,w22,w27,w30,w32,w34,w33,w35,w36,w37,w39,w38],[w40,w41,w31,w43,w15,w44,w42,w46,w45,w47,w26,w51,w50,w49,w53,w57],[w56,w58,w61,w60,w62,w64,w52,w66,w67,w68,w69,w70,w71,w75,w82,w80],[w81,w79,w85,w84,w89,w88,w87,w96,w97,w98,w94,w95,w100,w99,w93,w92],[w74,w104,w28,w103,w111,w109,w110,w108,w107,w119,w117,w115,w116,w118,w114,w124],[w123,w122,w139,w136,w137,w138,w135,w134,w156,w158,w153,w152,w155,w150,w157,w146],[w133,w149,w147,w148,w154,w113,w151,w174,w176,w178,w171,w177,w172,w175,w169,w130],[w145,w170,w173,w24,w29,w205,w211,w206,w209,w197,w198,w207,w208,w201,w210,w203],[w204,w192,w194,w202,w199,w193,w195,w200,w196,w254,w255,w251,w252,w253,w245,w244],[w243,w246,w249,w247,w236,w248,w250,w233,w239,w235,w234,w232,w241,w242,w237,w238],[w240,w166,w338,w337,w346,w347,w342,w343,w344,w345,w348,w321,w320,w322,w324,w336],[w339,w327,w340,w328,w330,w341,w331,w319,w323,w325,w326,w316,w307,w304,w312,w313],[w305,w329,w308,w332,w333,w334,w335,w309,w317,w318,w299,w300,w301,w302,w306,w310],[w311,w303,w314,w315,0x1100550011005500,0xc0c00000f3f33333,0xf0f0000033333333,0x550033007700,0x55555511555555,w294,0xffff0f0f00000000,0xf0f5f5f3f3f7f7f,0xffff111100000000,0xf0f00000f3f33333,0x11ff11ff,0xff000000ff330000],[0xff00ff0033003300,0xff00ff0033333333,0xffff0000ffff2222,0xffff0000ffff3300,0x333333ff,0x33337777,0x33773377,0xffff0000ffff33ff,0x55005533773377,0x303030303330333,0xffff0f0fffff0fff,0xd0d0d0d0d0d0d0d0,0xdddd0000dddd0000,0xdddddddd00000000,0xdddddddd11111111,0x1111111111ff11ff],[0xffff1111ffff3333,0x1155115533ff33ff,0x88888888bbbbbbbb,0xa0a0a0a080008000,0xaaa0aaa0aa80aa80,0xaaaaaaaa33333333,0xeeee0000eecc0000,0xeeeeeeeeaa00aa00,0xffffaaaaaa00aa00,0xeeccaa00aa00aa00,0xeeeeeeee88888888,0xf0f0f0f0c080c080,0xf0f0f0f0c0c0c000,0xffa0ffa0ff80ff80,0xf0f0f0f0e000e000,0xf0f0f0f0e0c0e0c0],[0xfafa0000faaa0000,0xfcfc0000fccc0000,0xff00aa00ee00aa00,0xffaaaaaaeeaaaaaa,0xffff0000cc880000,0xffff0000ee000000,0xffff0000eecc0000,0xffffaa88aa88aa88,0xffffaaaa88888888,0xffffff0088888800,0xffffff8888888888,0xffaaff00ff88ff00,0xffffff00ff88ff00,0xeeeeaaaaeeaaaaaa,0xffeeffaaff00ff00,0x33330000],[0xffffffff11111111,0x1155115511551155,0xa0a0a0a080808080,0xaaaa000088880000,0xaaaa0000aa000000,0xcccc0000cc000000,0xeeaaeeaa00000000,0xeeaaeeaacc00cc00,0xeecccccceecccccc,0xeecceecccccccccc,0xeeee000000000000,0xeeeecccc00000000,0xeeeecccccccccccc,0xffeeffeeff00ff00,0xeeeeeeeeee00ee00,0xfff0fff0ffc0ffc0],[0xfffff0f0ffffc0c0,0xfcfcfcfcfcccfccc,0xff00ff0088008800,0xffaa000000000000,0xffaaaaaa00000000,0xffaaffaacc88cc88,0xffcc000000000000,0xffcccccc00000000,0xffcccccccccccccc,0xffccff00cccc0000,0xffeeffeeaaaaaaaa,0xffff888888888888,0xffffcc00cc00cc00,0xffffffff88008800,0xffffffff88880000,0xffffffffaa000000],[0xffffffffcc000000,0xffffffffcc88cc88,0xffffffffcccc8888,0xffffffffcccccc00,0xffffffffee00ee00,0xffaaff00ff00ff00,0x8800880088008800,0xaa000000aa000000,0xaa00aa0000000000,w76,0xaaaaaaaaaaaa0000,0xcc00cc0000000000,0xffffccccffff0000,w162,w90,w63],[0xffffffffaaaa0000]]
def Zvo : List Zh := Zk Zd 512 5 (unB 41 0x6070e01136b03870089a5a1508042abc380911029 4)
def Zvp : List Nat := [327,73,4093,3901,906,3376,7722894,1336,2974,3503,4062]
set_option maxHeartbeats 0 in
lemma ZbS : Zc Ze Zvo := capStepP Zvp (by decide +kernel) (ZdJ Ze) (Zj 154 0 0 (Zb Zg 1 (unW 127 1))) (by decide +kernel)
def Zhe : List Zh := Zk Zd 512 6 (unB 54 0x38082a09008290e0224824020a4781c1609008290e1705824020a578081609008298a0205824020a4781c3809008290e020e024020a438080a09240290e02028243a0a4301c3804110291e0702824440a438080a0911029061904804220a438080a0900a19 15)
def ZpC : List Nat := [3381,906,926,3998,16244224,73,3573,327,1562,1821,2852,3579,16253902,38,2863,4063]
set_option maxHeartbeats 0 in
lemma ZpD : Zc Ze Zhe := capStepP ZpC (by decide +kernel) ZbS (Zj 154 4 0 (Zb Zg 10 (unW 0x311df0d0dfc7f07f07fc7fcbddf07fc7f0 3))) (by decide +kernel)
def Zhf : List Zh := Zk Zd 512 6 (unB 55 0x6020f038082c40c041e5a8105883808160e0202907010141c1a0520e0205838120a40c0419070241483808163b00829070102c34010520e02059e0020a41c04055a00414879140a090082907250141201053660202824020a41c8605048041483808ac0900829 15)
def ZpE : List Nat := [3901,73,906,4093,3364,2852,568,1561,3486,3993984,1107,3376,7722894,7695732,3503,327]
set_option maxHeartbeats 0 in
lemma ZpF : Zc Ze Zhf := capStepP ZpE (by decide +kernel) ZbS (Zj 154 4 0 (Zb Zg 5 (unW 0x4f0df3dbdf00d0df2 2))) (by decide +kernel)
def Zhg : List Zh := Zk Zd 512 6 (unB 50 0x200e1c0488ae0202824028858083c0400add60f03814089b581c04050226d60f03814089a581c040502269607010140887581c04050215560202a14085558180a840215560602810aae5581c3c04111a560209838081b580826b60206d 15)
def ZpG : List Nat := [67,3381,4093,14783041,2982,3376,32,4079,906,16244248,3998,926,15729614,107]
set_option maxHeartbeats 0 in
lemma ZpH : Zc Ze Zhg := capStepP ZpG (by decide +kernel) ZbS (Zj 154 4 0 (Zb Zg 8 (unW 0x72ff901efe901ef88c7f8f2f 2))) (by decide +kernel)
def Zhh : List Zh := Zk Zd 512 6 (unB 51 0x602099e808014c041e5d01002c01c04055c80580781c0a1a00b0070b81434014c7e020286802c0bc04050d0058228080a1a00a60c0102c3401600e020586802b80816040d0058038080ab800ae020586812014c040b09b980299a826043c805 15)
def ZpI : List Nat := [73,14113808,1561,15729614,1562,3381,3998,906,339,902,113,16242574,1330]
set_option maxHeartbeats 0 in
lemma ZpJ : Zc Ze Zhh := capStepP ZpI (by decide +kernel) ZbS (Zj 154 4 0 (Zb Zg 2 (unW 0xf50df4 1))) (by decide +kernel)
def Zhi : List Zh := Zk Zd 512 6 (unB 51 0x6854216809000c0e1c4f01200181c389d024003030717604a00e02028383498091213021e5803808167a00b0030104cf40148161373810029808d69c02005 10)
def ZpK : List Nat := [3901,902,2,4093,3993984,521,3571,4063,14113792,15729614,73,552,339,2872,3893,1538]
set_option maxHeartbeats 0 in
lemma ZpL : Zc Ze Zhi := capStepP ZpK (by decide +kernel) ZbS (Zj 154 4 0 (Zb Zg 10 (unW 0xcd4edf0cece901eff50dff50df434df360df4 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvq : List Zh := ((Zhe ++ Zhf) ++ (Zhg ++ (Zhh ++ Zhi)))
set_option maxRecDepth 16384 in
lemma ZL : Zc Ze Zvq := (Za (Za ZpD ZpF) (Za ZpH (Za ZpJ ZpL)))
def Zhj : List Zh := Zk Zd 512 7 (unB 60 0x6038080a04240293030080a09240296038080a040e8293030080a090e829701014120119029f0301c0a04110296038080a04110293030640801088293100141201088297010141201088297010141201052297010141201051ed6038080a0400a193030080a0900a198038080a090096d 15)
def ZpM : List Nat := [3381,906,926,3998,16244224,902,16250766,781,3376,3993984,1373,3870,1042,2853,4063,67]
set_option maxHeartbeats 0 in
lemma ZpN : Zc Ze Zhj := capStepP ZpM (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 32 (unW 0xc7f6ebdf84c7f6ebdf9cf466f3dedf0e8c7f00650001ffbd01ef8cf72f23e01ef3e0df2e01ef2b8fc7f6ebdf050001ff4d64df221df0b0001ff 8))) (by decide +kernel)
def Zhk : List Zh := Zk Zd 512 7 (unB 62 0x3168081609008290c180205824020a48038081609008290c0e0205824020a4603808160900829000e0205824020a40018083209008290c040b09824020a47010142c09008291c040507024020a6f010140809008291c040b02024020a47010143409008290c040b099f0020a4701014123c00829 15)
def ZpO : List Nat := [73,3381,906,3998,16250766,16244224,781,3364,327,3571,934,7695732,1107,3350,926,2856]
set_option maxHeartbeats 0 in
lemma ZpP : Zc Ze Zhk := capStepP ZpO (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 58 (unW 0xb1f0b1f486e01ef6a0001ff4925df8b1f18f5dedfb1f7bedf16fa50001ff6e01ef2c9fb9f321df44d26df45dedf4960001ff9e2df72f5e01ef004c8f3e01efb1f4160df6ebdff64df78edf401dfc8ff64dfa60001ff401df2e0dfd4f4e01efc60001ff2b1f4160dfeaf3e0df 14))) (by decide +kernel)
def Zhl : List Zh := Zk Zd 512 7 (unB 63 0x600e0202824020a4781c04050480414a4038080a09008298a070101412010521c460202824020a4385c0405048041487158080a09008290e7d0101412010520c0c4302824020a43808720504804148303008ac090082906060105412010520c0c0224824020a418182e0b04804148308008160900829 15)
def ZpQ : List Nat := [3901,906,73,16242574,16244224,3998,3364,327,3381,16253902,3376,1562,1561,1097,934,3573]
set_option maxHeartbeats 0 in
lemma ZpR : Zc Ze Zhl := capStepP ZpQ (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 25 (unW 0xfbedfe7edf53f2f60001fffbedf7eddfecf64df23e01ef401df674df2764df07f82f4df2f0df887e01ef9b817f 6))) (by decide +kernel)
def Zhm : List Zh := Zk Zd 512 7 (unB 64 0x80385c0a0900829000385c0a090082903031280a090082900200080a0900829031d0080a0900829031f8080a090082903120080a090082908178080a090082900178080a0900829bc030080a090082908228080a090082903228080a09008294b038080a090082921038080a090082944038080a0900829 15)
def ZpS : List Nat := [3901,906,73,16242574,16244224,3998,2982,521,3571,4093,327,7695732,1367,3381,1562,934]
set_option maxHeartbeats 0 in
lemma ZpT : Zc Ze Zhm := capStepP ZpS (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 54 (unW 0x450001ff6e01ef8af2201edf1e24e01efc50001ff925df6e0df0e45dedf45453e01ef4b4b46e0dfca0001ff4b7eddf550001ff6e01efca0001ff0e55cedf1e53e01ef25e01ef2550001ff360df8af2f64df53e01ef32f97f8e01ef32f2570001ffec85f 13))) (by decide +kernel)
def Zhn : List Zh := Zk Zd 512 7 (unB 60 0x38080a3b00829303008163b008293060080a1a008298038080a1a00829303008161a00829701014081a008298038080a78008293030081678008293030080ab4008290018a00a090082900183c0a090082980781c0a090082900781c0a090082930805c0a090082931685c0a0900829 15)
def ZpU : List Nat := [3901,906,73,3998,7722894,16244224,2852,1561,4093,3364,13602164,262,3870,67,4063,1113]
set_option maxHeartbeats 0 in
lemma ZpV : Zc Ze Zhn := capStepP ZpU (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 65 (unW 0xe25dedf251edf22e01ef227bf825260001ff2d9ff50df8215df2f0dfaebdf2f64df2e01ef2c7f26e01eff50df82f4df05f3e0df0e424452450e421e45245450001ff6e01ef0b0001ff53f2e2070001ff2d7f22520 11))) (by decide +kernel)
def Zho : List Zh := Zk Zd 512 7 (unB 62 0x622808160400829193e0205810020a5003808160400829b40e0205810020a4c038081604008291c042505810020a4f0301c380400829180e020e010020a470102c26040082908161331810020a47010141c040082918040536010020a43060080a3b00829200e02028ec020a43038080a3b00829 15)
def ZpW : List Nat := [73,3381,906,16250766,16244224,3998,12515214,1821,3376,67,3870,357,934,4079,3364,6]
set_option maxHeartbeats 0 in
lemma ZpX : Zc Ze Zho := capStepP ZpW (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 30 (unW 0x18f555df215dfd2f27fb1f02f0dfb1f5dedfb0f72f07fa40001ff07faebdfb1f670dfaebdfb1f670df6a0001ff239edf77edf401df2e9f6e01ef9b0001ff 8))) (by decide +kernel)
def Zhp : List Zh := Zk Zd 512 7 (unB 62 0x2f060080a0400829308a0202810020a46598080a0400829e80e0202810020a7f038080a04008291cba0202810020a460390c0a04008291c045c02810020a47012f40a04008291c04a002810020a4603808ac0400829180e020a810020a46038089204008293c0c0705810020a6f03008160400829 15)
def ZpY : List Nat := [3901,2974,906,2852,3998,16244248,16253902,3376,3993984,3870,1561,357,3573,1373,538]
set_option maxHeartbeats 0 in
lemma ZpZ : Zc Ze Zhp := capStepP ZpY (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 13 (unW 0x4b2e01ef2580e2820e89b17f 2))) (by decide +kernel)
def Zhq : List Zh := Zk Zd 512 7 (unB 64 0x3080080a160482903100080a0e0482903080080a0e0482903168080a0e0482908038080a0e0482900038080a0e048290303008160e048290603808164c0082906038080abe00829a1178180a04008290f031140a04008290f0801c0a04008290f1681c0a040082906039280a040082906038d80a0400829 15)
def Zqa : List Nat := [1373,3376,3901,16253902,16244224,2852,1561,906,3998,3993984,911,1107,3870,3366,73,1594]
set_option maxHeartbeats 0 in
lemma Zqb : Zc Ze Zhq := capStepP Zqa (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 39 (unW 0xae01ef50c51cdf80f5ae01ef29e01ef0850001ff8bf2251edf29edf2259edf29edf22e01ef2321df28b0fd2f9b2e74df5e74df80e20fbf5 7))) (by decide +kernel)
def Zhr : List Zh := Zk Zd 512 7 (unB 61 0xc0c0205810024e460c0102c08012728018080a090093918180a0400935d08c0c050200422bf4c070110408012330038080a160202918b4040507010148c180202838080a5007010141c040523038080a0e02029001c040507010148c0c0205838080a4c0202838d8040523030080a0e0d029 15)
def Zqc : List Nat := [1373,3381,3376,4093,3993984,3364,906,3998,781,16244224,2982,2,7695732,4015,926,1367]
set_option maxHeartbeats 0 in
lemma Zqd : Zc Ze Zhr := capStepP Zqc (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 29 (unW 0x1df001dffcedf6fddf001dffbedf029e6dfd84df2022c7f0e2921df29edf9e2df259edf0e27bf58d2f8cf 6))) (by decide +kernel)
def Zhs : List Zh := Zk Zd 512 7 (unB 60 0x3060080a0400ba53030080a0400b053060080a0400b053030080a16021353600180a04009353060080a04009358038080a04009353038080a04009353030081604009358018080a09009353010140809009353060080a16021393140180a04009393140300a04009398038080a0400939 15)
def Zqe : List Nat := [3901,16244224,2856,552,4093,73,4079,12513408,2852,2658881,1546,3350,3506,3543,3494,925]
set_option maxHeartbeats 0 in
lemma Zqf : Zc Ze Zhs := capStepP Zqe (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 4 (unW 0xd001efd001efa64df321df 2))) (by decide +kernel)
def ZdT : List Zh := Zk Zd 512 7 (unB 58 0x301078080d008b1c041e02024022c703008088c008b1c041e02230022c701078086d008b1c041e02004242c70107808011b8b1c041e02005162c7010780801620b1c041e02004282c703008160400b0dc040b0981002c3401808260400a89c0c020981002a24018083c0400b09 15)
def ZkN : List Nat := [329,552,15464334,522,4063,16177152,14783041,3573,3381,2982,3559,922,2991,3364,1353,3376]
set_option maxHeartbeats 0 in
lemma ZkO : Zc Ze ZdT := capStepP ZkN (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 44 (unW 0xeffdfa8cdf4360001ffd9f2e4dfee01ef460edf4260001ff16fe701efef7dfde2df041df40de7dfde01ef040de7df40221df49bffcedfd8f001dfe74df41d8f1d8f001dfe74df40d8f0 10))) (by decide +kernel)
def ZdU : List Zh := Zk Zd 512 7 (unB 60 0x30109426040086d30122426040086d80104cc6040086d30104cc6040086d30104d46040086d30104c080d0086d33f00816ea0086d80380816090086d80180826090086d30104c08090086d801808267c0086d30104c087c0086d3030082a0e020b13038083c04008b1301078c604008b1 15)
def ZkP : List Nat := [3901,2982,32,3573,12513408,14783041,15729614,67,3998,1369,926,327,4093,3350,3364,3360]
set_option maxHeartbeats 0 in
lemma ZkQ : Zc Ze ZdU := capStepP ZkP (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 44 (unW 0xb2e0df50edfd8f8b1f401dfd8fd8fe7cdf4d8fd8f674df0bf8cdfb1f5b1fb1f6e01effe01ef8b1ff90001ff4460001ff72fb1f40a0001ff460edf4360001ffd9fe8fd8f4d8fe7cdf4d8fd8f 10))) (by decide +kernel)
def ZdV : List Zh := Zk Zd 512 7 (unB 63 0xc0e020f0100269418180e1c02088d283011ac0809009b900030123408015220c0c024681002a441818040b0701036fe7580816040086d06060131408010da00066a09810021b41818d4130200436830800826040086d067e0104c08010da200e0209810021b4181c0413020043683010a426040086d 15)
def ZkR : List Nat := [3901,67,14112768,15464334,795208,552,4093,521,4063,2982,906,926,4079,3381,1546,911]
set_option maxHeartbeats 0 in
lemma ZkS : Zc Ze ZdV := capStepP ZkR (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 31 (unW 0x4005df460001ff590df35f4e8f001df440edf40edf0925df18f2b1f1001df44da0001ff925df9e6df256fddfb1f401df4003df80cdf 7))) (by decide +kernel)
def ZdW : List Zh := Zk Zd 512 7 (unB 64 0x30305c0a044709903120180405020c103030080a0e020c1ed030080a04008c103030080a3b008c103080080a09008c103030080a09088c103030080a0d009bd03030080a09009bd03030080a0d0e9bd03030080a090e9bd031d03004050207d08038080a090087d0303008160400bb1030781c3c04009a5 15)
def ZkT : List Nat := [32,3993984,2852,4093,3376,2991,14783041,3364,2856,4079,1107,3381,4063,15729614,1373,1091]
set_option maxHeartbeats 0 in
lemma ZkU : Zc Ze ZdW := capStepP ZkT (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 18 (unW 0x39edf29edf559cdfd64df1f01ef4f2fd64df1f01ef4f2fefbdfd8f003dfe74df0a0001ffd8f 5))) (by decide +kernel)
def ZdX : List Zh := Zk Zd 512 7 (unB 62 0x3060080a0e02099200e0202838082673038080a0e020990c0c02058380826430305c0a5e02099200e0202838122643078141c04048990c1e07028100226430385c0a04008990c180202810022648038080a0400899cc0e020281002264303008160400899200e020282402264307814080900899 15)
def ZkV : List Nat := [1373,552,3376,4093,7925888,3364,4091,14783041,4063,902,906,97,4079,327,1353,14113808]
set_option maxHeartbeats 0 in
lemma ZkW : Zc Ze ZdX := capStepP ZkV (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 0 (unW 0 0))) (by decide +kernel)
def ZdY : List Zh := Zk Zd 512 7 (unB 58 0x400c32090084600619020242411b030082a0400addc0c020283808c67030080a0400b19006060101408877030080a8f0221dc0c02028101287401818040502155c0c020296808557030080a0404955c0c020281002557030080a040e955c1e0702838082670385c0a0e02099 15)
def ZkX : List Nat := [522,16177152,4091,552,4079,2852,4063,906,73,3509,7925888,3364,1896576,3376,1091,1561]
set_option maxHeartbeats 0 in
lemma ZkY : Zc Ze ZdY := capStepP ZkX (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 43 (unW 0x750001ffde01ef674df67edf4de01ef67edf59cdf674dfdebdfd64df453fd8fd8f8001df3f01ef0051edf0f2fd8f3f01ef3f01ef8001dff2f8851edffaff2fd8f650dff2ff2fd8f7bf2f01ef7bf28f 10))) (by decide +kernel)
def ZdZ : List Zh := Zk Zd 512 7 (unB 59 0x60c300100261800c48060e0104500195c0c1c0208a0080301c380411404e06038700822800c0e1c0f0104500403c0e050488a008038080a09114006070e0101222800c0c1c020a8456038080a0400a216060101412014420060c0c8100211800c186002004230018198e0400846 15)
def ZkZ : List Nat := [906,3381,926,67,4063,7925888,16244248,1113,4093,4091,15729614,544,781,2852,4079,3870]
set_option maxHeartbeats 0 in
lemma Zla : Zc Ze ZdZ := capStepP ZkZ (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 30 (unW 0x35f2e0df2e0df850001ffe7f005dfdebdfe8f35f01cdfe7cdf4750001ff9bf650001ff01edf860001ff4e7cdf4d64df9b005dfd64dfd4fc7faebdfba0001ff35f35f 9))) (by decide +kernel)
def Zea : List Zh := Zk Zd 512 7 (unB 60 0x38080a1a04805303008161a0480500180826043c80530300826043c8050018083c04368053010543c043680530300808a5368053140180a041e0053140300a041e0058038080a091e00500401c04050492200401c04050487601380c0c190204a00000c186002186001818186002186 15)
def Zlb : List Nat := [1561,2852,4063,3993984,926,327,3571,16244248,4093,32,906,1113,3381,1562,3364,15729614]
set_option maxHeartbeats 0 in
lemma Zlc : Zc Ze Zea := capStepP Zlb (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 45 (unW 0x1e22f0df6f1df231df2331df9b235dfd60001ff664df67edffd91ab0001ff19e2df290df68cdfe701efef7df2e07cedf321df321dffcedf321df876f53f76f3f01efdfbdf43f01ef3f01effcedf44fcedff64df3f01ef9e0df 12))) (by decide +kernel)
def Zeb : List Zh := Zk Zd 512 7 (unB 60 0x4801c04050480600401c86050480600401c04560480600401c04150480600401c04490480600403c0e0b0480600401c2e0b048060040bc040b0480600403c0e1c0480600401c041c0480600000c32340480601380c320404806001864bc04048063010653804048058038080a1a04805 15)
def Zld : List Nat := [3381,4026,73,3998,3994248,1576,2856,926,7925888,15729614,4093,902,1091,4079,925,1561]
set_option maxHeartbeats 0 in
lemma Zle : Zc Ze Zeb := capStepP Zld (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 38 (unW 0x70001ff01edf8fe01ef2e89bc50001ff8af850001ff06f01ef6f01ef4d26df07bf3dedf02e0df05f01ef4fbedf4debdf6f01ef5f01ef02e2df5f01ef45c097f6eddf69f1c0001ff 9))) (by decide +kernel)
def Zec : List Zh := Zk Zd 512 7 (unB 60 0x80184004050d0058018b404050d00580183004050d00500183004050d00500401c04050d00580181c04050d00580301c04050d005801818040b0d0053060080a040d0058038080a040d0053038080a040d0050038080a040d00530300816040d00580181804055c00500401c940504806 15)
def Zlf : List Nat := [333,16244224,3506,3381,1561,1562,4063,906,3364,2982,911,3993988,1097,1367,4093,15729614]
set_option maxHeartbeats 0 in
lemma Zlg : Zc Ze Zec := capStepP Zlf (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 43 (unW 0x89b5f50dff50df426f267edf55267edfe3f0cf50df2428824260edf80cdfc7faebdf4f50df60edf0e280cdf27bf8321dfd9ffbf7f01ef76f2e0df 8))) (by decide +kernel)
def Zed : List Zh := Zk Zd 512 7 (unB 60 0x138180e1c0200600000d4e13020060018194e130200630102ddc13020050018183264020063038080aa602005001808329c02005303008167a020053030082aba020053168080a046400500181832340680601381832040680680181804055c80500401c040b1d8068018182e050d005 15)
def Zlh : List Nat := [73,3381,3506,14113808,1562,3998,2991,906,7925888,552,4093,4079,15729614,67,926,521]
set_option maxHeartbeats 0 in
lemma Zli : Zc Ze Zed := capStepP Zlh (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 55 (unW 0x5df9f01ef9f01ef00cdf400edf7bfb64df8f01ef274dfbdedf6e01ef670df46fddf80cdf160dffbedf4efbdf10664df4001df8d26df556dfd26df5c440407bf0925df8925df840cdf664df6fddf6fddf40edf664df80cdf6fddf6fddfacf060001ff57b0001ff925df 14))) (by decide +kernel)
def Zee : List Zh := Zk Zd 512 7 (unB 60 0x181c04054f01200183c0e054e81200181c04054e81200183c0c055d81200180816135b0120018082a1e5a81280181804050706900401c040b0702600400c04190702631d0300405020f1801818040553005801818040b3d00580311404052600581681c04052600500195c0c1c02006 15)
def Zlj : List Nat := [3901,906,3573,73,3993988,2982,67,781,3571,16244248,4063,32,3567,14783041,1107,1373]
set_option maxHeartbeats 0 in
lemma Zlk : Zc Ze Zee := capStepP Zlj (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 36 (unW 0x72f660001ffccf660001ff76f4a0001ff9bb50001ff58a0001ff8df01ef6eddf28f950001ffcf01ef2e2df51cdf5c7bf2f4dfefbdf8060dfbcfe74df5215dfbf01ef6fddff50df76faf01ef76f4e74df 10))) (by decide +kernel)
def Zef : List Zh := Zk Zd 512 7 (unB 51 0xc0e020a838091830040b07012803808160e0246070102c1c048c1e070e03809181c041c070123010543c0e0246020584c1c048c0e02029680918080a852d012303015085a024607010151e048c1e060e24409183c0e054f012 14)
def Zll : List Nat := [1821,3509,2856,32,2982,3994248,4015,2861,67,14113792,13602164,73,552,3384,3581,3893]
set_option maxHeartbeats 0 in
lemma Zlm : Zc Ze Zef := capStepP Zll (by decide +kernel) ZL (Zj 154 70 0 (Zb Zg 24 (unW 0x2f01ef2f01ef850001ff2f01ef6eddf2f01ef2f01ef6a0001ff2f01efdd2f01ef26f2f01ef8ef01efe9f0cfd50001ff0a0001ff360001ff76fccf360001ff4c0001ff 9))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvr : List Zh := ((((Zhj ++ Zhk) ++ (Zhl ++ (Zhm ++ Zhn))) ++ ((Zho ++ (Zhp ++ Zhq)) ++ (Zhr ++ (Zhs ++ ZdT)))) ++ (((ZdU ++ (ZdV ++ ZdW)) ++ (ZdX ++ (ZdY ++ ZdZ))) ++ ((Zea ++ (Zeb ++ Zec)) ++ (Zed ++ (Zee ++ Zef)))))
set_option maxRecDepth 16384 in
lemma Zp : Zc Ze Zvr := (Za (Za (Za (Za ZpN ZpP) (Za ZpR (Za ZpT ZpV))) (Za (Za ZpX (Za ZpZ Zqb)) (Za Zqd (Za Zqf ZkO)))) (Za (Za (Za ZkQ (Za ZkS ZkU)) (Za ZkW (Za ZkY Zla))) (Za (Za Zlc (Za Zle Zlg)) (Za Zli (Za Zlk Zlm)))))
def Zht : List Zh := Zk Zd 512 8 (unB 69 0x301c040502004220a4c0c02028240211052c07010140801052293030080a090082914800c0c0202810787b580e0202810020a3da606010141201051ed001818040502005de800c0c0202810028640060c0101408012da606060080a040096d80301c040502004b6800c0c0205810025b4c0c02028101a012db003030080a090096d 15)
def Zqg : List Nat := [3381,906,926,16244224,3998,902,16250766,3376,67,911,3993984,3364,1113,97,1821,2852]
set_option maxHeartbeats 0 in
lemma Zqh : Zc Ze Zht := capStepP Zqg (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 129 (unW 0xf90dfd0fb5f4b1d11efde11efe81df0c0a0dfd0fb5f1d11ef4bde11ef36fd81dfe10001ffd0f4b2e0001ff2ed250001ff7f11efd0f36ffa0001ff4b45fed0e312df15f1df5f1df312df0e5f1df312dff3fa1f97121ef160f0160f16121ef410001ffd0f312df4bc0f2ce0001ff140001ffd0f36f5f1dfc0f4b45f0c0001ff0895df4121ef3121ef1e03121ef0af1d11eff3f0a1f03121ef040e0814f40e1d0f6021ef1804f1abff3f1a1f3e10141f3fa1f38f4e14c7fd0fdcf1f3fa1f38f4e1d0f89fdf0afc9ddf1addff9fa90dfd0f432df8b1df 27))) (by decide +kernel)
def Zhu : List Zh := Zk Zd 512 8 (unB 69 0x401c040502024020a4c0e020281012010520070101408090082930300816040480414981804050d024020a400606010155001052c0701014083c008293030080a091e00414800c0c0202810900a40060601014081d052c07010140801190293030080a09008c814b01c040502004240a40060601014085f05262003014080108829 15)
def Zqi : List Nat := [1821,906,2852,926,4063,16244224,7722894,3376,1113,2991,3364,3993984,3573,3478,4091,902]
set_option maxHeartbeats 0 in
lemma Zqj : Zc Ze Zhu := capStepP Zqi (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 130 (unW 0x510001ff711dfcb1df4b1f29aff8f11bf611dfbb1df1e2d7f4e26d6d60fa10001ff2ca0001ff29e0df0bf25ab1df23b0001fff0f810001ffd2f9afd2f4411df9b1df910001ffc0f4b9e0001ffc0fc8f5244744f3f6d60fc0f44ecf0c7f4b0366df752df312df84bf0f0932df5f1df841e181f3f16d60f2e1841e181f3f16d60f2e1020001ff4b0e0001fff0f150001ff4b050001ff1af09fdf598fdf4b4b2e0001fff0f4b11c0f4b1bbf6d60fc0f1108e3fb5f6dfefdf0 23))) (by decide +kernel)
def Zhv : List Zh := Zk Zd 512 8 (unB 69 0x40180e0202824020a400c07010141201052000038080a090082930308c0405048041498182e0202824020a4c0c2b0101412010526063e8080a090082930300872050480414c00c0c0205824020a4006060102c1201052606010142c09008293030080a0e04804149840040502024020a4c5a0202810120105260c01014080900829 15)
def Zqk : List Nat := [2991,906,73,3998,16244224,16250766,3381,13602164,3366,1561,902,327,1113,3543,3870,3376]
set_option maxHeartbeats 0 in
lemma Zql : Zc Ze Zhv := capStepP Zqk (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 151 (unW 0x4b23b0df10ffb1df4b2e2edc0f204f24b224b2c0f236f2edd7f2bf22b1f22b1f295f2d7f72f04f22b1f2b0f2faf310001ff2b1fed0001ffb60001ff20bfb0ffafe90dfb1f2b1f402df7a1df5f11ef9be7fb50001ff8c0f4af11efc08df8c0f44fefdfc08df814f47b5f36f9b404f07fc08df86f404f36f85b0df10feb1dfdd8ec33f4a2f09f6021efd2f804fa2fd20001ff4d0001ffd2f7b0df10f45f36f6a1df1b0001ff1afe10001ff533fb121ef3e0001ff546dff10001ff54bb121ef2e0001ff546dfc10001ffcf11efa121ef2af97f99fdf10fc8f20bf0bf4805c8f24224811df10fdb1df 29))) (by decide +kernel)
def Zhw : List Zh := Zk Zd 512 8 (unB 72 0x30305c0a09008290003100080a09008291003080080a09008290003080080a09008291003168080a09008290003168080a09008299603030080a09008294203030080a09008298803030080a09008293003030080a09008291003060080a09008290003060080a09008290008038080a09008291003038080a09008290003038080a0900829 15)
def Zqm : List Nat := [3901,906,1113,16242574,16244224,3364,2980,1561,3571,4063,3573,327,7722894,3478,3381,2863]
set_option maxHeartbeats 0 in
lemma Zqn : Zc Ze Zhw := capStepP Zqm (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 167 (unW 0x72f52c0f455a7fc0f78fafdf7fefdfc0fb0f57faf50e437f44f37dfc121ef1e4010001ff0c0001ffc121ef47f11ef4c8f9b19f8b0df10f5c1df69f54b4530df530dfcf11ef840001ff530df8d0001ffa121ef4b530dfc8f5b1f7b0df160df4c1dfb1f54b4160df160df0bf840001ff160df4b5c0001ff0bf00160dfc8f0585f4b9ff50001ffaf11ef585f695df419f7e9f532fb0f470001ff546df516f20f10ddfb1f46b0df10f3c1dfb1f5217f54552551d0df524b52c1df5c9fe7f460001ff8bf272f060001ffb1fb1f66fb1f0cf710001ff2c0001ffbc0df10f10fb1fc9f8a1df1e0dfe91df44b0df10f0c1dfe60001ff5b8f5420e520e509f553f520b0001ff55 33))) (by decide +kernel)
def Zhx : List Zh := Zk Zd 512 8 (unB 69 0x1818040502320020a4c0c02028581a0105262d01014080d008293060080a0406804148030040502034020a4c0c02058101a010520060102c080d0082900181804054900414c00c0c02028ec020a400606010147601053003030080a1a008293030080a040d00414c00c0c02029e0020a4c0c0202810f0010530030305c0a0900829 15)
def Zqo : List Nat := [1373,3381,3376,3364,16242574,16244224,521,2982,906,4063,3993984,4079,2991,4091,3478,3573]
set_option maxHeartbeats 0 in
lemma Zqp : Zc Ze Zhx := capStepP Zqo (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 128 (unW 0x95fc0fc0f20fedf9fc7ff121efed95f33f40f40ff9f1af95f070df402dfbc1df95ff9f2203f2d0f0e210bf21f9ff9f1f0f95ff9f1d2fd0f1d2f0e1e121ef1f9ff9f1f0f95f95f233f03f4403fc0f74433fc0f433f41cfecfed1af8ec3e0df8c1df0cec2730df730df03fc0f1e7c0f4b730df1af7ed0880e0df774c1df060df8d121ef9afc0f1ed7c0fc8f060df36f5805f7060df2d121ef9afc0fed7b08df753af9b0dffafdf6c1df 22))) (by decide +kernel)
def Zhy : List Zh := Zk Zd 512 8 (unB 68 0x603808160400829606010a416040082960601094160400829003030083204008290030102c2604008296060102c260400829c07010142c0400829606010149e04008296060101470040082900601014700400829606010141c040082960601014e20400829c0701014980400829003030080a9300829003030080a7000829 15)
def Zqq : List Nat := [73,2991,906,12515214,16250766,16244224,3998,1561,2982,3376,3364,3543,3350,67,4091,3381]
set_option maxHeartbeats 0 in
lemma Zqr : Zc Ze Zhy := capStepP Zqq (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 192 (unW 0xb2f57f17f9b0001ff41f0c86fb30001ff6021efd2f04f41f872f960001ff612df10f2dc3aff0f895df04f10fdb0001ff58f04f10f4b4b2f0221ef44f47dfedc0f16f4b4404f4bbf730001ffc0f44004dced0f1f140c0001ff46021ef104ff1f1f1faa0df1f3f110f10f13bf1d1df1dc11bb0001ffc5fc85df41f48f1fa2f10f3bf2233f510001ffb121ef1b0001ff612dff0ff0f120fed18ddf99fdf10ff9f0ed10ff9fb2f12151c0ff3f1148f48f1f0ff9fc0fdcd121ef08c5fec0001fff3fb121ef799fdf10f002b2f2b2fb121ef747f710f060f2c0f33f5d121efc8fc0f10f2b2f99edc0f704f7f3fc0f98f2df8f2df936ff9fed2b2f44ed704f41d11eff3fc0f48f2df8f2df41cfecfed 34))) (by decide +kernel)
def Zhz : List Zh := Zk Zd 512 8 (unB 69 0x1818046502810020a4c1802328140801052606011cc0a040082900181804a90200414800c0c022b010020a400606010540801052003030089204008290018b4040b020041481c80c0205810020a4c20060102c080105262d03008160400829001830040b02004149818180205810020a600c070102c080105260603808160400829 15)
def Zqs : List Nat := [3901,73,906,12515214,16242574,16244224,3998,2982,3376,521,3573,3364,3543,522,911,4091]
set_option maxHeartbeats 0 in
lemma Zqt : Zc Ze Zhz := capStepP Zqs (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 152 (unW 0x258f10f258f10f10f4bb2f11c0f4b1f3f6dc0f110f10f2bdced0cb0001ffb2f0e1540001ff1f3f6d1110f10f2bdced1cb0001ff1221efb2f0e4540001ff41d11eff3f6d449f11ef9f11ef4dced0cb0001ffb2f11c0fa40001ff1f3f6dc0f110f10f2bdc109b0001ff0e1540001ff1f3f6d1011402df0e1dd20fb2f2b11d2f1f3f6d1612df9f11efe121ef412dff9f1f0fec66fc5fba0001ff840001ff47f10fb08df41f9b0001ffc5fa2f840001ff036f9b0001ff40e1740001ff1f3f6d1110f10f1dc119b0001ff41fc5f4740001ffa2f10fab0001ff810fdc48cf10f 28))) (by decide +kernel)
def ZhA : List Zh := Zk Zd 512 8 (unB 69 0x181804f202810020a4c0c0278814080105262d010a40a040082930600852050200414b01c042902810020a4c0c022e0140801052606012f40a0400829303009e005020041498b404a002810020a4c0c0250014080105262d010940a04008293060084a050200414c01c042502810020a4c0e02128140801052007010940a0400829 15)
def Zqu : List Nat := [3381,906,16244224,16242574,3364,73,1561,3896,3573,12515214,4063,934,1562,3543,3571,3567]
set_option maxHeartbeats 0 in
lemma Zqv : Zc Ze ZhA := capStepP Zqu (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 57 (unW 0xc0f20fa70dfed110f42ff1ddf0f1ddf10f42f09fdf45f1ddf612df858fbbf10f8120f07f2b2f10fc7f0a4f110f202110f42f22bf10fdc410f3e2ec40f0bf0e0001ff48f48f2dcedf0f 10))) (by decide +kernel)
def ZhB : List Zh := Zk Zd 512 8 (unB 68 0xc038080a0400829c45038080a0400829c07118080a0400829606238080a0400829606408080a0400829c07158080a0400829606310080a04008296063a0080a04008296062e8080a0400829606400080a0400829c073e8080a0400829606011fc0a04008290030310c0a0400829c07010e40a0400829606011600a0400829 15)
def Zqw : List Nat := [3901,16244224,16242574,2856,73,12515214,3998,911,902,3571,1561,3364,906,327,3478,3573]
set_option maxHeartbeats 0 in
lemma Zqx : Zc Ze ZhB := capStepP Zqw (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 99 (unW 0x2e2b1f1e2ddabf6d4b67f48f48f2dc5f0f4b4c0001ff82ed2c0fa7f9b8fcdf6d612df1cf0af0af10f2c0fc5f4710f2a7f340001ff2b5f612dfabf895df10f0895df110fbcff3f58f710f258fb2f710f2340001ff6d6d07f1cf10fbcf33fb2f11c0f81abff3f6d1c0f110f10f1dc100120cf6d612df895df1d11ef6d10f0 16))) (by decide +kernel)
def ZhC : List Zh := Zk Zd 512 8 (unB 72 0x6064f8080a04008291010038080a04008290610038080a04008290010038080a0400829102d038080a0400829062d038080a0400829002d038080a04008299606038080a04008294206038080a04008298806038080a04008293006038080a04008291e06038080a04008294806038080a0400829100c038080a0400829060c038080a0400829 15)
def Zqy : List Nat := [3901,906,926,2852,16242574,16244224,3376,1561,3993984,3573,4063,1113,2974,2991,97,3478]
set_option maxHeartbeats 0 in
lemma Zqz : Zc Ze ZhC := capStepP Zqy (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 85 (unW 0xc0f2785fa4f82afa60001ff570001ffacfc30dfc30dfa40001ff4b2a121ef20fc30df6da1f9bf4b0bfc30df2221ef20f0dfb1f670df6d1df450402df470001ff85f670df670dfb1f4b20bf20f670df4b6da1f0bf00670df402dfc8f5f11ef02fa0001fffaf130001ff2fa0001ff2acfa20001ff2e3ffa0001ff820fa50001ff2209fdf8bf20cfe9f6d4b550001ff98fdf5d0001ffb1f45 19))) (by decide +kernel)
def Zeg : List Zh := Zk Zd 512 8 (unB 69 0xbc0c0202810020a4006750101408010526063a8080a04008290018d40405020041498186a0202810020a400666010140801052606330080a0400829039030040502004149840180202810020a4c740c01014080105262d060080a040082930320804050200414c0188a0202810020a4c0c450101408010530064f8080a0400829 15)
def Zln : List Nat := [333,3381,3376,16242574,16244224,12515214,3998,906,521,2982,3573,3364,327,3543,911,1113]
set_option maxHeartbeats 0 in
lemma Zlo : Zc Ze Zeg := capStepP Zln (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 151 (unW 0xf3f2bb0001fff3fe30dfe30dfc0f0a0001ff4bb20001ffe30dff3fa1fc0f4b48f48fe30dfdced0241103f251f3fa1f2110f10f1dced122c5f45710f21221ef0e403f2541d11eff3fa1f2410f10f4dced02258f45710f211c0f51f3fa1fc0f110f10f1dc10225710f220f3e2f3fa1f0bf48f48f2412dff9f1f0fccf4b2af560001ff4b47f10f47fec2cf2af19f1d0df1bf10fad1df24b454be70df52510f66f28a0001ffbc0dfb70df7d1dfc0f21850001ffb70dfed228d0001ff710fdc 24))) (by decide +kernel)
def Zeh : List Zh := Zk Zd 512 8 (unB 69 0xc0c4a02810020a4006061b0140801052003030f80a0400829001bd004050200414800de60202810020a417806010140801052640030080a040082902001804050200414999c0c0202810020a40ce0601014080105263a030080a040082931f8180405020041498900c0202810020a605e0601014080105262f030080a0400829 15)
def Zlp : List Nat := [3901,16244224,926,906,902,3998,16242574,3376,1113,521,3993984,3573,3559,3364,3543,911]
set_option maxHeartbeats 0 in
lemma Zlq : Zc Ze Zeh := capStepP Zlp (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 161 (unW 0x1b0001ff33f14f0e1050001ff411a1f0e1ed17b0001ff33f14f0e15411dfdf1a1f0e1ed0233f14f11c0f7416da1ffefdfc0f11ed04b33f11c121ef4b16da1fc121ef115f11ef04b33f110bf4b16da1f47f0bf112221ef47f047f233f40e1c0f67f33f116da1fc0f0e14221ef0bbfbbf895df45bbf240221ef44c0f350001ff4b44bbf6da1fc0f44edf0f33f0af9af20af22c0f9af23221ef26da1fc0f12edf0f4beaf17350001ff1bf04beaf14784b895dfd40001ff98fdf066f6a0001ff4b0001ff895df45 25))) (by decide +kernel)
def Zei : List Zh := Zk Zd 512 8 (unB 69 0xc0c0202838080a600606010141c09052003030080a0e0482900183004052600414c0180e0202930020a4006060102c9801052003030080abe008290018a00c050200414800c1e0602810020a400628060140801052628030300a04008298078180e050200414983c0c0702810020a401e060381408010520030305c0a0400829 15)
def Zlr : List Nat := [3901,1373,3376,16250766,3993984,2852,521,12515214,906,3998,3364,73,4091,3543,3870,552]
set_option maxHeartbeats 0 in
lemma Zls : Zc Ze Zei := capStepP Zlr (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 264 (unW 0xcec21a11ef45f45f67f99fdf6db121ef7c0f99fdf720f7afdf740f729fc0f77f77fe7fecf45f0559bb01df777f77fdd1dfe4f52845f45f586db121ef7c0f77afdf729fc0f77f77fe4f1cf45f1af446df705f54116021ef1504f1f3f6d412dff9f1402df55f11ef1cf11af5ca0001ff2ed0df0c7d1dfda0001ff116021ef1450001ff04f2bf3f6d412dff9f136f36f11cf8221ef1afeaf11edb121ef504f140ff3f40f6d140f29f4221ef546df546df17221ef1ed1af1af1421e45221ef220f4bd0df50e42af40f29f2ecf77f77f445221ef0a1df421e4ed220f40c5441dfdf42af40f29f2ecf77f77f44ed0420e46221ef220f4bd0df50e42af40f29f2ecf77f77f0e4f91df225577f77f23afc60001ff77f77fed5ed77f77f2b9f2220f25b0001ff22ed22d10001ff81dfdf40f77f77fdd228df77fde0001ff2edf0f2c0f445221efc0f720f442af6d40f29fc0f77f77f4ecf45221ef0 43))) (by decide +kernel)
def Zej : List Zh := Zk Zd 512 8 (unB 72 0x640030080a0400b2500037c0080a04009190003290080a04009190606290080a0400919a006038080a04009190606038080a04009190006038080a040091900030300882040091906060101408014a1190606010140801091190003030080a0400bdd0003030080a0400bd90003030080a0400bd50610030080a16020291003030080a0e02029 15)
def Zlt : List Nat := [1373,16244224,1561,13602164,4093,2,2982,12515214,906,4063,2991,3559,3381,3896,3364,3998]
set_option maxHeartbeats 0 in
lemma Zlu : Zc Ze Zej := capStepP Zlt (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 129 (unW 0x96f403f92fed510f09221ef0003f9221ef09221ef0e04021221ef0e403f200dcdc4dc0204dc2c7fdc4dc023121ef0003f23121ef003121ef48f48f0dcf0f81221ef0e404dcdc0dc04dc018ddf4dc02abf4403fc0fc0f4dcdc4dc0f8f9214fbbf9903fc0fc0f90edc214f4403fc0fc0f4dcdc4dc040f32f747fb121eff9ddf57f10f1af8ecaf0001ff710fdc 18))) (by decide +kernel)
def Zek : List Zh := Zk Zd 512 8 (unB 69 0xc0c020281002f940060601014080165a6063a0080a0400b2d8018180405020049a800c0c0202810024d4c7e0601014080126b003030080a04009398018300405020049c800c180202810024e4c740c010140801272606060080a04009390018180405020059498bc0c020281002ca4006060101408015fa003030080a0400b25 15)
def Zlv : List Nat := [1373,16244224,3901,3376,4093,32,4063,906,521,3559,2,2982,3993984,12515214,73,3571]
set_option maxHeartbeats 0 in
lemma Zlw : Zc Ze Zek := capStepP Zlv (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 125 (unW 0x44e0f1b5f6c140fe0f112f1ede0f5e0f04f1140fede0fed12f96f1e0fed20f89b8d0fddecbbff30df57f16d27f19cf0c17fc70df89bd0f72f64f14f1bf9b2af8d0fe4f64f14f1bf02afddbbfc70df064f1bf64f16d64f8164f2af1bf86f64f64f1ed9af4b3221ef04f16d40fed1f1fed29f4ed54a221ef0e4bbf6d6dc11df40fa221ef4401ed9af4b3221ef04f16d40fed11ed0 19))) (by decide +kernel)
def Zel : List Zh := Zk Zd 512 8 (unB 67 0x18180e020a810022c40000c041e0200458803030083c04008b1006020a8780801163818041502034022c7030082a0404804588030300808a5008b1c0c020a810da01163818041502004242c7030082a04008dc58e06010540801458b1c0c020a810021416200c0c020581002a240181804150200584803030082a0400be9 15)
def Zlx : List Nat := [73,552,16250766,12513408,14783041,4063,2982,926,2,3381,3559,4091,911,3364,1369,1137]
set_option maxHeartbeats 0 in
lemma Zly : Zc Ze Zel := capStepP Zlx (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 194 (unW 0xfcf482f882f090df12f12f4190df98190df407f4ec0e49b9ec4190df07f84210001ff90e412f0321ef64f1f49e0001ff67f46ec4682f090df82f82f6f221ef4882fb0f6882fc221ef12f12f6412f82ff1f0493e4510001ff12f12f429f4e0001ff82f80111ef019df82f470df1addf12f019df84f5df82f482f26f7bf12f29fcc1df436f1cf82f470df82fb10001ff82ff221ef1af82fc221efa7fa7f4f1ff1f482f7e0001ff80911efc221ef82f040911ef8dcf482fc221ef12f0882fc221ef12f09be221ef412f0e20001ff482fc221ef12f5d0001ff0881a1f0d221ef12f12f11d221ef10f10031df04a1f4c221ef12f12f00c221ef29f00eb3f44afdf019df07f04fcf4df4b221efb3f29f12f12f4ecff1f29f440 35))) (by decide +kernel)
def Zem : List Zh := Zk Zd 512 8 (unB 69 0x1818180205810021b600c070102c08010da6060380816040086d303008520b02004369818042505810021b4010030104c08010da0000180826040086d80181804130200436800c0c0209810021b4006020584c08010da6060102c26040086d30300816040680436c00c0c0205824021b4c0c020581012010da0037d8082a04008b1 15)
def Zlz : List Nat := [2991,16242574,329,12513408,14783041,2982,4063,32,67,926,3364,3381,1373,4079,3506,3573]
set_option maxHeartbeats 0 in
lemma ZlA : Zc Ze Zem := capStepP Zlz (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 180 (unW 0x48d22f8d22f12f12f17f41f09f41f10f12f12ffcf48d88d41f12f12f96f14f820f8df221ef12f58f9b8df221ef12f2021ef1414f05f41570001ff1114f4321ef4321ef1112f6321ef1f1f14b0f969fa4f481e3f14169f914126f0e1914112f6321efc20001ff1f1f15d0001ff0e122fa4f41f5321ef69fa2f4321ef12f99b467f8d41f8d8d27ff221ef118f8dd2f818dd221ef12f12fd20001ff112f8df1fcd0001ff191441e112f12f110f11412f12f8d9b8dd2f12f8a2f541dfa2f10f1021ef8d1dfd60001ff4f5df8d48dd2fa00001ff12f10fdc1df60321ef9190df640321ef2321ef60321ef40321ef1321ef12f02021ef12f412f012f 32))) (by decide +kernel)
def Zen : List Zh := Zk Zd 512 8 (unB 69 0x1818460202834021f4c0c0202aac1a010fb003030080a090087d3038080a04048043e983c0c070e01002694c0c0701070080134a00303008d604009b9303008320406804dc800c041902024026e40060601011540137200303008820400a910019f8040b020043698400c0205810021b4cfc060102c08010da0030600816040086d 15)
def ZlB : List Nat := [73,552,14783041,15729614,14112768,67,4079,4063,3381,4093,2982,926,522,2991,906,3364]
set_option maxHeartbeats 0 in
lemma ZlC : Zc Ze Zen := capStepP ZlB (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 158 (unW 0x92fa7f20f432df3021ef8f1df3021ef600001ffc5f7dc33faf0001ff4010001ff1f8f100f0fdc33f2f0001fffcf9b4af0cdcfcf49b4afdc226df780df92fb2fb321ef0780df8321ef4c7f780df5cf0f08321ef00f47df0270dfd0f45c767dfa321ef4767dfc00001fff37df8321ef440449321ef460df05c08321ef0dcdcf37dfdc08af0d0001ff00492fb2f9321ef436f445c460df0448321ef08321efdc0f1ff47dfdc0dc092fb2f989b4f221ef4d221efdc4dcdc053f92f922f17f12321ef18f17321ef12021ef11ec841fc5f22f151dfa2f92f4922f22f1f221ef1d221efdc1dcdc1 29))) (by decide +kernel)
def Zeo : List Zh := Zk Zd 512 8 (unB 71 0x1980c0c0202810021f71018180405020043e80031a8080a040087d00060c0101408010fa1818180202810021f480301c0405020043e8606238080a040087d0006060105408010fa000c0c0205810021f43030080aff020043e860601015fc040087d00060202bf408010fa000c0c027e010021f40040180405068043e9003030080a0d0087d 15)
def ZlD : List Nat := [73,12515214,906,12507136,67,14783041,4063,2982,3571,32,3364,2991,4093,3896,3559,2852]
set_option maxHeartbeats 0 in
lemma ZlE : Zc Ze Zeo := capStepP ZlD (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 105 (unW 0x1dc07dc4038fd321efdcc321efdcdc041838fd321efdcc321efdcdc1c5f40c321efc321eff51df7f0fe321efc321eff0fecfb2f438fd321efdcc321efdcdc0b2f138fd321efdcc321efdcdc1f0f13f0f10f0fdc4310933df038f30edc6c3b2f31546df0338f3dc0dcdc3226df13cfb2f48f11714f138f14fdcd0fd0fdc1dc 16))) (by decide +kernel)
def Zep : List Zh := Zk Zd 512 8 (unB 67 0x181804054181002307030080a2e0680460e0601014080d008c10060601014120118381804051702402307030080a040480460803030080a04088c10060601014080180200c0c0202810026f401818040502074de803078180a040087dc1e060381408010fa00c0c1702810021f4018186c05020043e803030f80a040087d 15)
def ZlF : List Nat := [552,2991,3506,16177152,902,16250766,12515214,2856,4063,2852,3364,67,1113,1561,4079,32]
set_option maxHeartbeats 0 in
lemma ZlG : Zc Ze Zep := capStepP ZlF (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 172 (unW 0x45ec1dc3021ef10aff0f3021ef54b3f5ed504f58e4fa1f5136f6ced16c14b0f6c4b3f33ed87afdf3de11efdc6ddcdced4121ef0b3f000af40f0e0a1f04dcdc0afdcdc04b3f338804f340ff2f33a1f331edc314b3f338161df04f340ff2f33a1f331edc314b3f40440f38f3421efa1f38f38fdcdc0dc42fdc0f321ef3421ef0f0f42fb3f0a7f40f2421ef38fa1f38f38f0edc42fdc0f321efb3f340f2421ef38fa1f38f38f0edc42fdc3f321efb3f37003b5f2421ef1421efa1f1421ef1421ef0e0421ef42f0421ef3f321ef 26))) (by decide +kernel)
def Zer : List Zh := Zk Zd 512 8 (unB 72 0x6603030080a04008990003038080a04008991003030080a09008990607010140809008990003030d80a04008c18403030080a04008c13003030080a04008c1e403030080a04008c10610030080a04008c106ac030080a04008c10701030080a04008c10606038080a04008c10606010a40a04008c10606010940a04008c10606010147004008c1 15)
def ZlH : List Nat := [333,16177152,3506,14783041,2982,4093,32,2856,3364,7925888,2991,4079,4063,906,67,4091]
set_option maxHeartbeats 0 in
lemma ZlI : Zc Ze Zer := capStepP ZlH (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 79 (unW 0x9be4f03cfec48f003fecf0f0f0f1e042ff0f12f042f8c5f70cdd9afdd0ca4ff0f0095fb2f303fed56c33ededfcf5226df95f95f20fededdcff9ddf95f20fed40ff0fed8ddb2f55ddc5f536ffcf58f45eda61df96f04f20f58f04fed 12))) (by decide +kernel)
def Zes : List Zh := Zk Zd 512 8 (unB 71 0x20063501014021480040400e0202804290008018180415008520010060380816010a40020060601064021480018082a1e02004290003030080a0400c090006060b8141c04132400c0c0202838082673018180405070104c8003038080a0e02099200606010141c09132181c040507010122640018182e05020044c9003030080a0400899 15)
def ZlJ : List Nat := [73,906,4079,522,16244248,3998,3571,14783041,4093,2852,7925888,32,3364,3509,67,926]
set_option maxHeartbeats 0 in
lemma ZlK : Zc Ze Zes := capStepP ZlJ (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 102 (unW 0xedbd2221efbded82f6021ef8ded82fa30001ffdcdcfbf4df1d11ef44b2f04421eff1f1addf1addf1d11ef0ff4df40f42f0f1f40f53fb2f0a7f0e4f020ff1f012f089b72f07f1f09be4f03cfec48f0f0f0f0f0e0b0f20ff1f0f0f12f08c5f70cf0f072f9afdd0c32f86fb2f0a7f20ff1ff0f0f0f67f0012f089be61df7f1f098fdf0 17))) (by decide +kernel)
def Zet : List Zh := Zk Zd 512 8 (unB 60 0x303064080d008468018800a09008468038080a09008460018640809008460018183204090463100140809090463010543c0400a2e303008820400c123010543c0400b123030080a0400c0d8018a00c050085280183c0c05008528018a0180500852820018040500852817818040500852 15)
def ZlL : List Nat := [1113,906,926,3998,522,3381,7925888,16244248,4093,2852,16250766,4079,4091,67,4063,781]
set_option maxHeartbeats 0 in
lemma ZlM : Zc Ze Zet := capStepP ZlL (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 85 (unW 0x82fd0f92f00c67f0d1df0a0dfbd20f981df4f90dfbda7fb5fda0001ff82f092f892f092f0d50001ff0e00cf37df9b40acf82f092f92f092fd60001ff004ffcdfd7f040f66c0bd92f1d0001ff7addfffcdff75df48dcbf4df4d221efd75df4631dfdcff8df4214fe0f11a7f3121efe0f20ff1f60f5421ef10f0dc03f 16))) (by decide +kernel)
def Zeu : List Zh := Zk Zd 512 8 (unB 60 0x1818040b024163030080a38021da3030080a4f0233a30305c0a0e0223a3030080a0400a213030080acd020463030080a83020463030080a2e068463030080a2e048463660180a04008463100300a04008463140300a040084631001816040084680181832040084630301c380400846 15)
def ZlN : List Nat := [906,3381,4093,32,3376,14113808,2852,3364,3993988,4079,781,4063,1113,926,67,4091]
set_option maxHeartbeats 0 in
lemma ZlO : Zc Ze Zeu := capStepP ZlN (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 81 (unW 0x8d1a6fa6f20f41120f140f71ddfffcdf1addfa6fb5f99ddfd50001ffb5f814f11d0fedc0f8a0001ff20f04f114f60f1ed14fecf04f071ddff2f47211ef47ff2fed4f3dfffcdff75df9c0001ff7addf4f3df47ff75df210001ff5021efdd45021ef89021ef5021ef88d5021efa81df1a0df82f5021ef9b8d0f530001ff6c14f482fa6ffcf5b0c5d1df 18))) (by decide +kernel)
def Zev : List Zh := Zk Zd 512 8 (unB 62 0x3078900c050208a0c1e5703014082288078180e050208a9c1e06038140822832b81804050208a200c07010140822a70301c04050208a000606038700822830781c0a040488a0c0e0202810122283078180a041508a0c0c02028105422830301c38040088a0c04150f0100237832b8180405021a2 15)
def ZlP : List Nat := [906,67,926,2982,3901,3994248,357,3573,3571,7925888,2991,16244248,2974,1369,552,4063]
set_option maxHeartbeats 0 in
lemma ZlQ : Zc Ze Zev := capStepP ZlP (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 77 (unW 0xbdb5f2af842fbd2af691df3a0dfbdec8fcdfdd01fdfcfcdfbd491dfbdbbf42a0dfbd4cfd0fcfcdfbdc021ef840001ff65b07fdd4590df53f8426f21ddfdd6e3f5bbddde20001ff443d0001ffbd4e20001ff9af14d0001ffbdf20001ff01fdf9c0001ffbdd0f40c021ef6340001ff5b42f0c5d1df831dfff8df42f00bd47f 16))) (by decide +kernel)
def Zew : List Zh := Zk Zd 512 8 (unB 60 0x32b81804050204a30333c04050204a3030080a640204a3030080a5e0204a30300882040084a3010543c040084a30106408090084a00183004050217e001818040b0217e80181804050697e0018a01805021863140181805021860018300405021863030300405021863140300a0400986 15)
def ZlR : List Nat := [906,522,911,4079,2852,3994248,3571,32,4093,4063,3381,14113792,926,7925888,1113,2983]
set_option maxHeartbeats 0 in
lemma ZlS : Zc Ze Zew := capStepP ZlR (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 80 (unW 0xbdffcdfbdffcdf96f20f20f42ff1ddfbdffcdf1addfbdffcdfe0ff2f8ddcf4130001ffa15dfdcf4482f96f14fdcfe60001ff4468f68f4e0f1e0f42ff1f60f8d1e0f1e0f42ff1f60fedbd68f68f20f80e442f4f1f60fbd4868f68f20f4e0f11e0f42ff1f160fbd44bd891df 14))) (by decide +kernel)
def Zex : List Zh := Zk Zd 512 8 (unB 62 0x3030080a77048760c0e0202810121d83030080a04150760c740601014083283120180405020ca0c740c01014083280018188605020ca0c0c020293c083283030080a0e020ca0c500c02810023288038080a09008ca0ca4020281002948303008820400a520c0c0202810030667018800c050204a 15)
def ZlT : List Nat := [906,1821,2982,2,3571,4093,3994248,926,4063,32,4079,7925888,14113808,2991,1113,3364]
set_option maxHeartbeats 0 in
lemma ZlU : Zc Ze Zex := capStepP ZlT (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 88 (unW 0x8421ef540001ff44f5dff2fbd4330001ff9aff8f11bf9e1dfbdd0f4064fbd60f1bf7211efbd7211ef64fbd1bf7211ef68f68f1f1f40f6d16d1f1ddfbd20fbd64ff2fbd44a0dfbd432df3afbd48d4366dff0f0911eff0f753dff0f114ff0fedf0f504ff1f1f1ff0f7421eff0f14f60f160f40fedf0f14f10fed040fbd20f20fb91df 17))) (by decide +kernel)
def Zey : List Zh := Zk Zd 512 8 (unB 62 0x3030300405020760c0cad01014081d880301c0405020769c0c0701014081d80018187205020760006060102c081d83030080b08020760c0c02028e0081d83030080a5a020760c0c0202c1c081d83030080a042c8760c0c02028112a1d83030080a77068769c0c02028101a1d8801818040504876 15)
def ZlV : List Nat := [906,2991,2,902,4063,926,3994248,3571,32,4093,3559,7925888,1561,14113792,2982,3381]
set_option maxHeartbeats 0 in
lemma ZlW : Zc Ze Zey := capStepP ZlV (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 57 (unW 0xbd44bd46a0dfbdf90001ffd0f8fcdfcfcdfbdfcf68f68f0e0e0f33ff1f18d1411e0f33ff1f10ebdccf2afe0f4e0ff2fbd4447ff2fbdbd8421ef261dfd0ff75dfbdd0f5a0dfbd4f5dfc91df4d0f 10))) (by decide +kernel)
def Zez : List Zh := Zk Zd 512 8 (unB 69 0xc18020281078014c0c0c01014083c00b006038080a041e0053031f40405020f002800c0c020581078014c0c02028101a3c00b003030080a091e00500000c18020281091000c0c0c010140848801006038080a042440000181872050212200000c0c02058109100200606010141248800709030080a040ec00001830040502076 15)
def ZlX : List Nat := [781,906,4063,902,926,3994248,3573,3571,2,3559,32,16242574,67,3381,14113792,97]
set_option maxHeartbeats 0 in
lemma ZlY : Zc Ze Zez := capStepP ZlX (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 139 (unW 0x33f540001ff103fe0f03ff1f14f03f10f914fab0001ff03f160f1c5f9b47f0c7fcfcdf47f03fe0ff1f1ecf1133fb2f103fe0f03ff1f14f03f10f914fb08df03f0e133f0aff9f0536dfe91dfc5f47f68f68fa6fa6f33f411e0f1cf33ff1f160f40fbda6f448a0dfbda6fd91dfd0fcfcdf68f68fa6fa6f33f6c11e0ffe11ef33ff1f40f40f1bf1df40f8d1a6fa6f33f411e0f1cf33ff1f140f7a0dfbda6f4f5dfd91df4d0ffefdfa6fbda6f47211ef68f68fa6fa6f33f411e0f1cf33ff1f160f40f 25))) (by decide +kernel)
def ZeA : List Zh := Zk Zd 512 8 (unB 72 0x80301c040b150060003030080a34150060003078400a04150060027030080a04150060003030082a0415006000307818380415006000303008380415006000303008d6045500600080180816133e00600030102c26043e0060003030082a04460060003010543c044600600030300816043c8050003030082a0436805e403030080a041e005 15)
def ZlZ : List Nat := [73,552,2856,3381,3994248,926,522,4091,14113808,4063,14783041,1107,2982,3364,4093,1137]
set_option maxHeartbeats 0 in
lemma Zma : Zc Ze ZeA := capStepP ZlZ (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 106 (unW 0x6021ef8d01fdf60f8421efa6fa7fd0fb5fbdf0f01fdf1afdfa6fbda6fa7fd0fb5f82f0111ef40c021effcf01fdfa20001ff5e1df82f0111ef40a2ddf4c1ddfc95dfb3fb3f4d75dfaa0df8b3fb1f4d0f60f241df4b3f9af4fd1df8c5fcf4df40b31df4cf4df9af49b0001ffb2f0881a1f014ff3fd221ef6021ef9f3f11d221ef1b2f0808a1f1a1df0911eff3fc221ef019df0f3f00c221ef020fb3f160f160f47f60f 21))) (by decide +kernel)
def ZeB : List Zh := Zk Zd 512 8 (unB 69 0xc1e070e010120180060701070080900c00301064d604048060018082a1e0202403000c040b09810120180060f02838080900c00310014bc040480680181804050d02402800c0c02028681201401003080080a2a00c0031e8400405150060040600c02028a80300204806010145401801010038080a2a00c00801818040b15006 15)
def Zmb : List Nat := [1113,906,3381,522,14113808,3571,3364,3998,7925888,1576,1561,2852,926,4093,16242574,327]
set_option maxHeartbeats 0 in
lemma Zmc : Zc Ze ZeB := capStepP Zmb (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 86 (unW 0x9421efc021efd9f4f8f4320001ff0c0001ff82f4140001ff4f8f4ce1dfe8fa15df0e4bbfbbf1a11efd31df29f49af4c85df4be1df441df29f49af4c85df1432dfef0001ff9421efbd240001ff2aff0f1afdfbd92f9b01afdf59b060001ff7960001ff4cf7a1df5214fc8f553121efc8f536f36f3121efc08dfc08df736f807df36fabfc8f60f446df7546df36fd0f20fd0f01fdf 19))) (by decide +kernel)
def ZeC : List Zh := Zk Zd 512 8 (unB 62 0x3038080a34048069c0620028101201980183c0a04048060c1e24028101201831205c0a04048060c7e0202810120188178080a04048060cae02028101201a7038080a04048060c0e020a810120183080081604048060c180205810120188038081604048060c0e02058101201b301808320404806 15)
def Zmd : List Nat := [906,3381,3364,1113,552,3994248,4079,67,4063,902,7925888,14113808,3506,926,3366,911]
set_option maxHeartbeats 0 in
lemma Zme : Zc Ze ZeC := capStepP Zmd (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 60 (unW 0x8421ef4a4ff8ffe11effa11efbdba1df44ffcdfbd42fdcfbd42fbd8f0001ffbd442f432dfda0dfbdcfcdfbd2b5fbdecf8fb5f082f4240001ff4f3dff8f488d8d440f1dfca0df8dcfcdf88d4b1ff8f1ee1df82f444f3dff8f 11))) (by decide +kernel)
def ZeD : List Zh := Zk Zd 512 8 (unB 60 0x8018180449048068018182e0b04806801840040b04806801830040b0480600401c040b0480680181c040b0480680301c040b0480600400c0419048068018081613048068038080a16048063030080a77048063080080a2e048068038080a0e048060018800a340480630305c0a3404806 15)
def Zmf : List Nat := [906,1113,3998,3381,3994248,4093,522,3364,32,7925888,911,2852,3571,15729614,1091,926]
set_option maxHeartbeats 0 in
lemma Zmg : Zc Ze ZeD := capStepP Zmf (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 87 (unW 0xab0df2b1dfd0f9b0df0b1df8011ef8b0dfb421effa1dfd0fb0fb1f4d0f72f5b0df510001ff8b1f450001ff04fb1f60fabf60fcd1df849bd0f1b0df1e414f044f37df5c404f460fabfe20001ff60fbd1df0b0df541dfb1f4d0ffa0dfe4fcfcdf98fdf72f4dcff2fb421ef661df262df47fea0df140001ff98fdf7afdfa421ef8021ef8021ef20fca1df00420f42f8f2dff1f0f0f1e012f0a7f 20))) (by decide +kernel)
def ZeE : List Zh := Zk Zd 512 8 (unB 64 0x40bc04050480690018180405048064b0401c040504806210401c040504806440401c040504806080c01c040504806080781c040504806081201c040504806080388c040504806080385c04050480608038ac0405048060801818860504806080380872050480608018180456048060801818041504806 15)
def Zmh : List Nat := [906,3901,4093,3364,3994248,522,1113,3998,2982,7925888,15729614,3376,67,3381,2974,1316]
set_option maxHeartbeats 0 in
lemma Zmi : Zc Ze ZeE := capStepP Zmh (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 67 (unW 0xcec0df68f5fa1df557dfdf4afdf560fabf60fa1f60f5b90df6b1df20f4d0f9c0df4f3dfd4fd91df8c0dfd4f2c91df350001ff7c0dfec2b1df432df820f1dfdf5c0df09fdf3af204f191df9b1dfdf9fedf8858f9b2b5feb0df1021ef5b1dfd0f42f81021ef4f3df04fcb0df4b1dfd0fbb0df3b1df0111ef 15))) (by decide +kernel)
def ZeF : List Zh := Zk Zd 512 8 (unB 69 0x20060601014340160060601014081a00a003030080a040d0050000200628028240300001003078141201800003078f40a0900c0000403c0e050480600400c20170282403000010070b8141201801003031280a0900c0000410004050480600400c740202824030020063f010141201801003120080a0900c0031e890040504806 15)
def Zmj : List Nat := [3901,906,73,3998,3993988,4093,2982,522,3364,3571,521,16244248,7925888,926,1351,1107]
set_option maxHeartbeats 0 in
lemma Zmk : Zc Ze ZeF := capStepP Zmj (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 141 (unW 0xc9b50e8c08df14fb2fb2f4807df67f060df060df770c36fabf05f6d8ecc5f0c79aff1f40f0cbb1df214fb2fb2f40e060df3121ef3221ef7c08df807dff1f3121efc8f7abfc8f6d40f36f082e424abf459b2e420e41dfdf4529f29f92f492f92f4f1f92f0e2f0f420c9d0dfec3af2e2291df1dfdf2ec58011ef0c5d0df20b1df2a7f2abf6d23d0df7b1dfc5fd0f8420f0e4f33df404f4abf6d6d20f5330001ffec0001ff4bd0fa20001ff7d0001ff4b4d0f5b0001ff4b9fedf29fabff0f92f92f 25))) (by decide +kernel)
def ZeG : List Zh := Zk Zd 512 8 (unB 64 0x27030080a340680627100180a040680627030ac0a040680618030d80a0406806ae030080a0406806030310c0a04068060303008920406806030600816040680603010543c0406806030102c260406806080183004051d806000401c04051d806080181c04051d8060801818040b1d80603030080a2e1d806 15)
def Zml : List Nat := [2852,4079,2861,906,3994248,522,3571,32,2991,7925888,4093,3364,14113792,73,3870,2982]
set_option maxHeartbeats 0 in
lemma Zmm : Zc Ze ZeG := capStepP Zml (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 55 (unW 0x8421eff7ddfbd9c1df58fd421efa7f0ebd42fc421ef8d69fa15dfc9ddf1e0001fff1fc9ddfecbd260fdd6e0df68f68f28f2df7c1df295f204f2f0f60f6d6d60f295f9bbd95f60f3e0df8d0e0001ff60fbd761df14fdcf432df60f 12))) (by decide +kernel)
def ZeH : List Zh := Zk Zd 512 8 (unB 61 0xc0c5802810e0018606010145c5900c3030d80a042c8061818041502164030c0c02028d12a019003031280a0d00c81201804050680640400e0202834030c0cd0010141a01900603808160d00c801818041906806181804053b83403600c02028b81a01862003014680d00c3030ac0a3406806 15)
def Zmn : List Nat := [906,926,2,2982,2991,3994248,4079,3506,902,7925888,3870,3901,15729614,32,4093,4029]
set_option maxHeartbeats 0 in
lemma Zmo : Zc Ze ZeH := capStepP Zmn (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 28 (unW 0x29f29f895df895dff1feded1dfdfed1d11ef03f12fed1521ef2221ef0521ef6021ef6021efed4f3df0e03f6da10001ffedf421efac1dfe421ef 8))) (by decide +kernel)
def ZeI : List Zh := Zk Zd 512 8 (unB 62 0x8030080a6c0200600060f029c4080183030081671020060c200202a0c080180018183234020060c400602990080183030ac0a64020069c0c0202a600801830305c0a5e020060c0e0202978080183030080b0a020060c0c4702a5c080183032580ad1020060c0c0202a98080143168080a4c02005 15)
def Zmp : List Nat := [906,2991,4079,2852,292,14113808,522,4063,7925888,1113,3571,4093,3364,1042,3381,3993988]
set_option maxHeartbeats 0 in
lemma Zmq : Zc Ze ZeI := capStepP Zmp (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 114 (unW 0x8e0df92fcfcdfd0fdcf40f60f5521ef5521ef92f495f2020f42ff1f260f460f095f60f8d0e92f47f45f47fc021ef058f0403f03f4f47dfd9fc50001ff04040f58f0e0858f9021efa7fb5fa7fb5f0f8f58fb5f02b5f00af0afa7f0af69f092f0f0f6cecf9d1df01afc08dfc08df20f933dff1f1af40f4521ef4521ef038f38f3521ef1af38fc8f14f10bfc8f2521ef0f1f10bf5c04dfc04df20f803dff1f60f60f14f60f0542df 21))) (by decide +kernel)
def ZeJ : List Zh := Zk Zd 512 8 (unB 62 0x3060080a4f020060c0c020593c080183030080b0b020060c0c3e028e00801b1030080a38020060c0c020a8e0080183030081638020060c1e07028380801830385c0a0e020060c180202838080188038080a0e02006cc0e020283808018303008160e020060c0c0202968080183030080ad202006 15)
def Zmr : List Nat := [906,4079,522,73,552,3994248,4093,3571,3364,2982,7925888,3543,16244248,1381,2991,1561]
set_option maxHeartbeats 0 in
lemma Zms : Zc Ze ZeJ := capStepP Zmr (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 38 (unW 0xbd20f8d20fbdd421efbd82f8dbd895f1afdfbd8bd171df9e0dfbd8cfcdf27afdfbd88d070001ffbd57f442fb5f03bd581df40 7))) (by decide +kernel)
def ZeK : List Zh := Zk Zd 512 8 (unB 60 0x3080081613020068038081613020063038081613020063010a4161302006301094161302006301224161302006001808828d02006303008828d020063010543c630200680102c26630200630102c26630200600180826af0200630300826af0200630300816a30200630102c26a302006 15)
def Zmt : List Nat := [3573,3901,32,2856,2982,3994248,3364,3998,1369,522,926,14113808,911,7925888,922,4093]
set_option maxHeartbeats 0 in
lemma Zmu : Zc Ze ZeK := capStepP Zmt (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 62 (unW 0x7e0001ff2af47fb10001ff8d0fb1f84a2ddff8f1896fbbf20f8cf03f58f1760001ff9cf12af1bf8404f0f6d060ff3fc9f45d0001fff8f4f10001ff8b1fd0f8f8f1e41f0f6d6d15dfdf460f03fa2fdf46df221ef941df58f 11))) (by decide +kernel)
def ZeL : List Zh := Zk Zd 512 8 (unB 60 0x18300460020063030300460020063078900c1c020068078180e1c0200680301c041c0200600181804c70200630300816c502006001809a61e020063038082a1e0200630781c381e02006303808381e020060018096013020063030096013020060019a81613020063031a8161302006 15)
def Zmv : List Nat := [3573,3901,32,2856,3994248,73,522,4063,926,911,7925888,16244248,2982,3571,4079,3381]
set_option maxHeartbeats 0 in
lemma Zmw : Zc Ze ZeL := capStepP Zmv (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 94 (unW 0x82f1e4b3f1e4630001ff60f82fc5f4c021efbcf791dfde0dfc021ef96fc9f01fdf591dfce0df82f96f0cf0111effefdf8d44b2f4b3f1e45b0001ff60f09feaf1460f60f070001ff0b3ff80df004b3fe0f360001ff4a2ddff8f4a40001ff96f22ddff8f47b0001ff9bf96f4a2ddff8f4231df1b3f3d1df414b3fe0f131dfc5fc85dfef0001ffdefdf84b3f442fb3f0e460f351dfc5fc85df 19))) (by decide +kernel)
def ZeM : List Zh := Zk Zd 512 8 (unB 63 0xc0c026a82c08018000c0ca705810030001818050d0200600030300a180400c00065201104080181818a4022081003500301c044102006060603808820400c000606013500801819000c026a01003001380c0c1902006620303008320400c00060c0106408018000c500c30010030314018186002006 15)
def Zmx : List Nat := [3901,3573,3376,32,2982,3994248,926,522,4063,906,1113,911,7925888,14113792,4079,4091]
set_option maxHeartbeats 0 in
lemma Zmy : Zc Ze ZeM := capStepP Zmx (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 104 (unW 0x8d8d1e0f082d1df1e0ffe11ef6d18d4e0f4e0f6d60f8d4e0f4e0f6d60f8d44e0f4e0f6d60f8d4b11df8d42f42f8dfcf48d189fdf116d60f8d96f403f20fc021ef003f0f47df004d9f16f6b6f0ffcdf27f0f1ddf01addf82f403f60f60f6d82f0e404f37df046d6d18f60fc021ef1e442f49b40c60fc021ef03f79f 16))) (by decide +kernel)
def ZeN : List Zh := Zk Zd 512 8 (unB 60 0x303174040b02006303200040b02006303008fe0b02006001818860b02006303008b00b02006306008520b02006303008b80b020063060084a0b020068038084a0b020063038084a0b02006303008ca0b02006306008ca0b02006303008e60b02006303009120b02006001809aa0b02006 15)
def Zmz : List Nat := [4093,2856,3901,32,3364,3994248,2852,3571,2,4063,14113792,4079,7925888,911,1373,3381]
set_option maxHeartbeats 0 in
lemma ZmA : Zc Ze ZeN := capStepP Zmz (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 46 (unW 0x6521ef1e8d195fb3f120f18d8d96f8da211ef8d58f1a211efa30001ff8d95fc85df04f8d2afa18df4c85df8da211ef8d58fa211ef8da211ef431df8d11bf8d195fb3f120f60f 9))) (by decide +kernel)
def ZeO : List Zh := Zk Zd 512 8 (unB 60 0x1998040b02006303198040b02006308030040b0200631d030040b02006303208040b0200680801c040b0200630801c040b0200680601c040b0200630601c040b02006001b58040b02006303358040b0200630311c040b02006303204040b02006303188040b020063031d0040b02006 15)
def ZmB : List Nat := [902,3901,323,906,4063,926,3994248,32,3571,4093,16244248,7925888,781,333,4079,3896]
set_option maxHeartbeats 0 in
lemma ZmC : Zc Ze ZeO := capStepP ZmB (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 66 (unW 0x8d133fb2fe0f1e0f6d40f42f8db2fb2f8d42f47feaf8d42f1bf8db2f1f0df8d7c1dfd0f47f8df0f96f42f47f5d0001ff8db1fd0f8df8f96f48d133f4e0f14e0f6dde11ef40f42f8dc5f48d96f0af8dc5f48d42f8d96f1 11))) (by decide +kernel)
def ZeP : List Zh := Zk Zd 512 8 (unB 60 0x1818940b020060018186c0b0200600181a1c0b020060018187c0b02006320018040b02006333818040b0200631d018040b0200631f818040b02006312018040b02006817818040b02006317818040b020060019d4040b020063031d4040b020060018d4040b020063030d4040b02006 15)
def ZmD : List Nat := [902,3376,3901,552,3573,3994248,4079,2,906,781,4063,7925888,16244248,333,926,3364]
set_option maxHeartbeats 0 in
lemma ZmE : Zc Ze ZeP := capStepP ZmD (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 88 (unW 0x7521ef133f92fb2f11a1fb5f9521ef133f92fb2f11a1f40f8521ef133f92fb2f11defdfb5f7521ef133f92fb2f1fefdf36f1cffefdf6da1fb5fb5ffefdf8d96f48d0af57f8d11bf3b0001ff8d148d4f0df8dd0ffa1df8d48d133f92f411cf6da1f40f8dc5f48d433f92f441cf6da1f40f8d58f4 15))) (by decide +kernel)
def ZeQ : List Zh := Zk Zd 512 8 (unB 60 0x180a24150200600180a22150200600183004490200630303004490200680301c044902006001818051002006001818050f020060018a00c0b0200600183c0c0b020060018a0180b02006314018180b020068078180e0b020063078180e0b02006001818d40b020060018182e0b02006 15)
def ZmF : List Nat := [3901,906,3998,67,926,2982,1113,3994248,97,4093,521,3571,7925888,16244248,4079,2856]
set_option maxHeartbeats 0 in
lemma ZmG : Zc Ze ZeQ := capStepP ZmF (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 88 (unW 0x82f44e0f4e0f6d40f42f82f4e0f4e0f6d40f42fc421ef14e0f1e0f6d40f42fc421ef46f0dfc421ef2b1dfd0f8d1e0f1e0f6d40f42f8d4e0f4e0f6d40f42f9521ef3e440f42f9521ef3e440f42f9521ef2e440f42f9521ef5f0df9521ef1b1df01fdf9521effcf5321ef44a2fdf1e4defdf40f42f9521ef4e0f4a7fe0f6d40f42f 17))) (by decide +kernel)
def ZeR : List Zh := Zk Zd 512 8 (unB 60 0x183086050200630303086050200680301c860502006306008b00502006306008b80502006803808b8050200630600a26050200600183004a90200600183004560200630303004560200680301c04560200600183004150200630303004150200680301c041502006001818b01502006 15)
def ZmH : List Nat := [3901,906,4093,32,2852,3376,3364,3994248,4063,2,926,14113792,911,1113,7925888,4079]
set_option maxHeartbeats 0 in
lemma ZmI : Zc Ze ZeR := capStepP ZmH (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 73 (unW 0x68f68f4120f6da1f1bd4cf0dfbd5b1dfd0fbdf1f20f6dbda211ef6decbd04fbda211ef6db521efb521ef4120f6da1f60f82f14120f6da1f60f82f48f0df82f4b1dfd0f82f0e40af6da1f60f82f47f0df82f3b1df0111efa521efa521ef9f1f0af9f1ddf6da1f91addf 14))) (by decide +kernel)
def ZeS : List Zh := Zk Zd 512 8 (unB 64 0x817830040502006036b8300405020060001c5404050200603082c4040502006310801c040502006081d01c040502006081f81c040502006031f81c040502006900301c040502006ae0301c040502006310311c0405020060306188040502006030617404050200608039740405020060306450040502006 15)
def ZmJ : List Nat := [906,3901,902,3573,3376,32,3993988,16244248,4063,926,522,7925888,4079,1561,73,3364]
set_option maxHeartbeats 0 in
lemma ZmK : Zc Ze ZeS := capStepP ZmJ (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 43 (unW 0x550001ffd0f4beaf21f111ef33f226da1f40ff0f96fe9f0cf2d0f1bf550001ff82d0f821dff8f96fc90df6b1dfd0f40ffcf96fffcdf96fd0f432dff1fa1fe40001ff2f21dfa1f 9))) (by decide +kernel)
def ZeT : List Zh := Zk Zd 512 8 (unB 62 0x80301c6c050200600060c8e014080180018307c05020068406066c0140801838d8180405020060e3406010140801b1200180405020060e3206010140801b1178180405020060e3006010140801836b8180405020060007170101408018001c580405020060c7e0c0101408018312030040502006 15)
def ZmL : List Nat := [906,3901,292,4093,2852,3376,4079,3993988,2,16244248,521,4063,7925888,73,926,902]
set_option maxHeartbeats 0 in
lemma ZmM : Zc Ze ZeT := capStepP ZmL (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 50 (unW 0x550001ff92f5d0f2e0f92f2e0f1a1f40f2e0f92f2e0f6da1fb5f96f2296f423b0f223f111ef2e0f92f2e0f6da1f40f2e0f92f0e0f6da1f40fa21df4 8))) (by decide +kernel)
def ZeU : List Zh := Zk Zd 512 8 (unB 62 0x30795c0c05020060c1e241a814080198018a018050200600060f06014080183140401805020060c503a060140801800183ca40502006201e10038140801a7078180e050200600060c0b81408018312019b2050200600060c2501408018303030940502006200c0725014080180018306c0502006 15)
def ZmN : List Nat := [906,3901,292,3581,2852,3376,3993988,926,2,16244248,4063,1097,7925888,1561,4079,2991]
set_option maxHeartbeats 0 in
lemma ZmO : Zc Ze ZeU := capStepP ZmN (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 58 (unW 0x5d1df420fdcf2292f4220f24a1f3aff1fdf92f4220f24a1f601df92f201fdffcf4d1df2e0f92f2e0f20f6da1f03f4e0f92f1e0f20f1a1f4401df92f7b1dfd0f4e0f92f1e0f20f1a1f 10))) (by decide +kernel)
def ZeV : List Zh := Zk Zd 512 8 (unB 69 0x200610010141c09800008038080a0e04c00801818040b0702600000c1e050701013000c0c020a8380809800003010641c0404c003030080a5a02026001818040547810130020062d01014980160062d030080a4c00a03101c740c050200601880c1e060281003000c503a0301408018006c01f8180a0400c008508bc0c0502006 15)
def ZmP : List Nat := [3901,906,73,4063,3993988,522,16244248,521,2852,3571,32,4079,4093,1091,14783041,3364]
set_option maxHeartbeats 0 in
lemma ZmQ : Zc Ze ZeV := capStepP ZmP (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 105 (unW 0xec547f5c0c810001ff910001ff28f2dfcd1df26d227afdf2b01dff021ef8e0001ffc5fd2f910001ff650df650df520f8f2dff1f40f1e2e021efc5f432dff2fe021ef00650dff37df6d6d0cd0001ff5c040f5c5c0072f650dff75dff2fc20001ff650dff75dff2ff2f5fbfc04df402df14f803df402df1402df1dc11e60001ff04ff1f542df402df14f40f6d36f56d1dfc5f36f060df77fa6f95f95fa6f95f95f97f5021ef2f1fdf0cf4ee0001ff95f01fdf5cfcdf 23))) (by decide +kernel)
def ZeW : List Zh := Zk Zd 512 8 (unB 60 0x30385c040507012001818041507012801818040b07012001818040b070123030080a2e0701200181804052d0120018d404058f0120018180405478123030080a0e6901200183c0c05488128030080a0e3601230305c0a0e2f01200181c04056d01280184004050b026801880040507026 15)
def ZmR : List Nat := [906,4015,911,522,2852,3999,3994248,32,3376,3573,3381,3364,1113,14113808,3993988,1561]
set_option maxHeartbeats 0 in
lemma ZmS : Zc Ze ZeW := capStepP ZmR (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 109 (unW 0x64f3cf3cffa11ef42f42fe021ef7bf64f0e3fbe1df4afdf0af411dff021ef64f8fe1dfd2f20ff021ef060001ff64f900001ffb0fae1df4afdf20f860001ff64f20f20f8710001ff820ff2f83e0001fff2f4afdf20f64f0003f2003f03f4afdf20f8d10001ff0e0001ff20f0e0f2f4afdf20f64f120001ffbf4dff2f4afdfa6fa6f95f253f00e1df95f4afdf20f42f2d10001ff64f20f25e0001ffb5f4afdf432dffafdf64f03cf248f0f0fa1f220f82421ef432df1af5c011df64f42f5bd1df5c 25))) (by decide +kernel)
def ZeX : List Zh := Zk Zd 512 8 (unB 62 0x31201804051701200060f030141c04800183c0e05070120006068f8141c04800181c2e05070120006061b0141c0480018d404050701220060c010141c048001830040507012001007010141c04801981c040507012840607010141c04880181c0405070120c1e07010141c04830388c040507012 15)
def ZmT : List Nat := [781,2856,4029,2852,4015,32,3994248,2,3506,3381,73,3999,3364,16244248,3993988,2982]
set_option maxHeartbeats 0 in
lemma ZmU : Zc Ze ZeX := capStepP ZmT (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 135 (unW 0xa6fe60001ff1bf564f02b2f2b3ff2f0f2f060f240f64ff00001ff3cf48fb3fa4f2f0f7e0001ff260f2240f64f05b2fb3f0a7f71ddfb08dff2f60f40f64f3e0001ff3cf248fb3f2a7ff0f60f240f64f05b2fb3f071ddfb08df6c60f40f64f002b3f060f40f811df64f26f0001ffb3f264f5e0001ff02b3f260f40fdde10001ff64fa00001ff3cf248f7f0001ff2f0f60f27afdf240f264f700001ff3cf248fb3f2f0f60f240f64f96fa4f3cf6e1df611df64f9bb3f264f3cf3cf1afdfa4f1e1df64f3cfa7f4f3df 25))) (by decide +kernel)
def ZeY : List Zh := Zk Zd 512 8 (unB 60 0x3078400e050b01231f81804050b01230803004050b01231d03004050b01280801c04050b012308018040b0b012 6)
def ZmV : List Nat := [2856,73,552,4029,3381,16244248,4015,2991,3993988,2989,3885,2852,14783041,67,925,1561]
set_option maxHeartbeats 0 in
lemma ZmW : Zc Ze ZeY := capStepP ZmV (by decide +kernel) Zp (Zj 154 344 0 (Zb Zg 11 (unW 0x205f2440001ff6c0001ff2a11df25cf021ef45f 3))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvs : List Zh := (((((Zht ++ (Zhu ++ Zhv)) ++ (Zhw ++ (Zhx ++ Zhy))) ++ ((Zhz ++ (ZhA ++ ZhB)) ++ ((ZhC ++ Zeg) ++ (Zeh ++ Zei)))) ++ (((Zej ++ (Zek ++ Zel)) ++ ((Zem ++ Zen) ++ (Zeo ++ Zep))) ++ ((Zer ++ (Zes ++ Zet)) ++ ((Zeu ++ Zev) ++ (Zew ++ Zex))))) ++ ((((Zey ++ (Zez ++ ZeA)) ++ (ZeB ++ (ZeC ++ ZeD))) ++ ((ZeE ++ (ZeF ++ ZeG)) ++ ((ZeH ++ ZeI) ++ (ZeJ ++ ZeK)))) ++ (((ZeL ++ (ZeM ++ ZeN)) ++ ((ZeO ++ ZeP) ++ (ZeQ ++ ZeR))) ++ ((ZeS ++ (ZeT ++ ZeU)) ++ ((ZeV ++ ZeW) ++ (ZeX ++ ZeY))))))
set_option maxRecDepth 16384 in
lemma Zq : Zc Ze Zvs := (Za (Za (Za (Za (Za Zqh (Za Zqj Zql)) (Za Zqn (Za Zqp Zqr))) (Za (Za Zqt (Za Zqv Zqx)) (Za (Za Zqz Zlo) (Za Zlq Zls)))) (Za (Za (Za Zlu (Za Zlw Zly)) (Za (Za ZlA ZlC) (Za ZlE ZlG))) (Za (Za ZlI (Za ZlK ZlM)) (Za (Za ZlO ZlQ) (Za ZlS ZlU))))) (Za (Za (Za (Za ZlW (Za ZlY Zma)) (Za Zmc (Za Zme Zmg))) (Za (Za Zmi (Za Zmk Zmm)) (Za (Za Zmo Zmq) (Za Zms Zmu)))) (Za (Za (Za Zmw (Za Zmy ZmA)) (Za (Za ZmC ZmE) (Za ZmG ZmI))) (Za (Za ZmK (Za ZmM ZmO)) (Za (Za ZmQ ZmS) (Za ZmU ZmW))))))
def ZhD : List Zh := Zk Zd 512 9 (unB 78 0x3030080a0900829801818040502024020a40060601014080900829001818040502144020a40060601014083c00829001818040502004640a400606010140801090290018180405020046e0a40060601014080108829001818040502004280a40060601014080105481001818040502004148a400606010140801051ed00400c0c0202810025b400003030080a040096d 15)
def ZqA : List Nat := [1373,3506,3364,3381,16250766,16244224,3998,2982,906,7695732,521,926,4091,911,3896,4079]
set_option maxHeartbeats 0 in
lemma ZqB : Zc Ze ZhD := capStepP ZqA (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 528 (unW 0x4b72f9b09f567f50c4b545fa2f54ba2f545fada2f590f7d7f69ffc745fa2f767f537f4b58cf7a0df45fa2fa51dfb60001ff7716f4b5ccf5a0df93f93fa2f45fa2f74f262df90fec51f66fa60001ff8ec4b0df735f74d51df5dcc5a2df0c9cf24a2fa2fada2f735f4bce31ef3c0df745f797e41df4772b7ddcb0df73f0001ff70b0001ff19b0df5d5da2fbccc54a2df78a0001ff027cad44adfc7fc71eedfa241ef9241effc447472b47cfc74147c5d5d4bccc42e31ef2e31ef40811ad90f0b0dffc1714b1412b0e19c3f15cf1b0f0011942df0e01151f190f09f1186b11adcb90f1ca0dffc191f991fc3f15cf191f991f14b1d41df4112b2e15d5d1bccc90f11011ba0df6b11adcb90f15fc1a4fdf0141ef8241efc3f14b1c41df4112b2e15d5d1bccc90f0122df11211ad90f5fc163fc1f7241ef6241ef191412b1e15d5d1bccc90f0e0110ceb9b0e190f7a0dffcfc7c0e124f5241ef0e1d5f9d5f14b12b2e15d5d1bccc90f001df1df0e1211ad90f771e041ef91f991f14b1b41df4112b115d5d1bccc90f09e1df11211ad90f5fc115d5d1bccc90f19412b2b1190f190fc3f1c3f18eb40e190f5a0dffcfc7c1e15d5d1bccc90f0dd91a41df4b112b2b1190f190f11811ad90fddfc0e15d5d1bccc90f4a0df1199cf4b11412b2b11651df1108188106b09b1e1adcb55f10cfc1015f15f191f15f1e15d5d1cccc0e102c3e02c2e0ad0151f8051f0051f0051f5e015f8e05d5d0e0bccc2e0 67))) (by decide +kernel)
def ZhE : List Zh := Zk Zd 512 9 (unB 78 0x606158080a0400829001818fa0202810020a400606010e40a0400829801818042902810020a400606010a40a0400829801818042502810020a400606010940a040082900400c0c0205810020a4000030300816040082900181804050b010020a40060601014980400829004018040502034020a60060601014080d00829001818040502034020a401003030080a0900829 15)
def ZqC : List Nat := [911,906,73,12515214,16244224,16242574,4063,1561,3376,2982,3364,3478,3381,3573,4091,1373]
set_option maxHeartbeats 0 in
lemma ZqD : Zc Ze ZhE := capStepP ZqC (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 440 (unW 0x9b49b46d0001ff0e42b461f27f1c10001ff441463f2d24f5241ef161f44115d5d4bccc90f0e7f4aaf4ac0001ff0e42b461f0c0df14142d41161f41f70df441d2e31ef90f942df37f44aaf43c0001ff442b461f130001ff11442d14161f4145d5d4bccc403afeb167df560001ff63f5dcc85f167dfdd31efae31ef4b660001ffaafaaf2baaf61f5eb17aaf91f2deb63f63fa4f161fddeba4f5d5daafbccc90f08ece5f137fe60001ff5dcc0cb0f2e5fb241ef9e31ef9860001ff970df970df2b970df61f39f517970df2d37f161fe4fb8f15d5d970dfbccc90f018187b0001ff142b11b40001ff2b112d115d5d2bcccc1190c9b4849b0e2b1816f142b0cacf132fb30001ff140e2b912d0c142e10c9ec120001ff1415d5d2b2bbccc751df1842df11ec0e10cec1153f17c47c2b14e31ef8bf61fcb0dff7f184f2611ef7f0001ff2d1186fdfe041efcbf61f15d5d1cccc1151fcc100116f1161f761f17d0df17c47c2b1190f90f61f90f590f490f12d0e190f4bf4bf61f5c2dfc8f1cc2e31efcc5d5d1cc1cc61f9b12161f61f72f0e17cb17161f12d184f15d5d1cccc14bf4bf119be4f84f5d4bf4bf61f2461f61ff60dff60df10e74b7472b761f12d09f84f84f17f161fdd5d5df60dfbccc90f4bf4bf4e0df742df4b0c9b589b09f16f9b445f0c860001ff0ea2f732fa2ffaf950001ff3d0dfb51df71d0df5d5da2f3c0001ff362dfad0df642df 65))) (by decide +kernel)
def ZhF : List Zh := Zk Zd 512 9 (unB 78 0x620030080a040082900194c0c0202810020a600610030080a04008290018400c0202810020a60062d030080a04008290018b40c0202810020a401003060080a040082900000c180202810020a600606060080a0400829001818180202810020a401006038080a04008298018180e0202810020a400606038080a04008290000180e0202810020a400606118080a0400829 15)
def ZqE : List Nat := [3901,16244224,906,1113,16242574,3998,2982,3376,521,12515214,3573,3543,911,3381,3559,3571]
set_option maxHeartbeats 0 in
lemma ZqF : Zc Ze ZhF := capStepP ZqE (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 468 (unW 0x40c7d0001ff44b4e5fb241ef9e31ef42bd7f0e4819df61f132f449bf4b1e484125f9a0df61f41445d5d4bccc90f010cec221adad412b3b3b1161f35f4bce31ef0e161f0e15d5d174fcc90f019b17f05f5b0001ffe8f32f510001ffc3fc1f5dccc3f90cd7f4b0cfaf4b41b0001ff25fa30df2ba30dfa30df61f132f4b72cf4bab0dfa30dfc3fc1f7241ef6241efc3f9bf61f4b14b5d5da30dfbccc90fc3f0c3f22f41f132f3b0001ff8bfa2f1d0df3bfd83df741f41f4b90cacf4b4847b0001ff3bf2b3bf13bf61f1a2f4b71d4f4b710001ff3bf4b14b161f1003bf74fc8f90f0ba0001ff1441ca0001ff2e1abb20001ffab2e15d5d1cccc1190cd7f4b30001ff2d0001ff4faf122f9122f22f1410cd4f1abfbfab300001ff14122f191dd142e1ec93bfb50001ff415d5d22f11bccc951df1c42df0e1ca0001ff41f4ba0001ffb20001ffa2f5dcc90cccf2941f41f24130001ffec0d0001ff48b0001ff22f122f2b22f21fbf5200001ff1a2f5722f9cf127f12431df14b5d5d22fbccc5b42df4bdd67f2b9f66f430001ffed0001ff2ddca0001ff0e41fec27f110001ff741f9f0001ffda0dfec57fa50001ff5d5d41fcccc851dfa42dfda0001ff4ca0001ff120001ff5dcc4b8cf32f030001ffb0f0d0001ff49b0001ff241f41f2b41f41f237f5110001ff1741faf0001ffba0dfc60001ffd4f1257feaf5d5d41fbccc90f04b430001ff2ba0001ff0e0001ff2241f2241f2241f20c16f710001ff2261f218f2241f232f4b205f23f0001ffb30001ff241f440001ff217f4b261f32f0f0001fff30001ff71f71f41f241fbccc90f4cf2c66f500001ff8161f861f1ab9d0001ffabeb4112b1161fab9a0001ffab1eedfa241ef9241ef1e1f7f61f1e15d5d11dcc90f0 81))) (by decide +kernel)
def ZhG : List Zh := Zk Zd 512 9 (unB 73 0xc0c020a810022c54006060101408012320003030080a040091903030080a04288048c8400c0c0202930020a420062d0101408010520003168080a0400829083901804050200414cc80c0c0202810020a50806060101408010529603030080a0400829210181804050200414a200c0c0202810020a4600606010140801052e403030080a0400829 15)
def ZqG : List Nat := [3901,12515214,2852,906,16244224,16242574,1113,3376,521,4063,3573,3364,67,911,902,3478]
set_option maxHeartbeats 0 in
lemma ZqH : Zc Ze ZhG := capStepP ZqG (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 538 (unW 0x6fb84fb8b4687f4fbb80dffb987f40e807f87f48f31ef44fb84802f4487f49b49fb82d6840b8b87f45f31ef84470001fffb9cc4a81df6cc44cc4cc44e42dfc9f40848ec40ae31ef084e402f0dd70f2d0b8c04cccc4cc000cb0f4cd31ef1e0c40df90c40df0e04cd31ef70702f4004070f97f2d0e00b08c0e07cd31ef037f0440ccccc40df04cc440040cd31ef00cd31efd1fc241ef9241ef4cd31ef0cd31ef1e070f2d0b8cbc00cd31ef0cccc00ecc4090f815890f490fff0001ff1e12b2b118d0df1190f2d0b8c4bf4bf18d83df1cc2e31efcc5d5d1cc1cc22f132f0b0001ff1419bf2e11d0df0e12d0b8c13bf11e83df0e190cccf4e3f48bf13bf913bf3bf141db31effbf1d4f9b0df1413bf1912d4b140b18c1e1db31ef9413bf03bf11dc3df5c2dfeb31ef10112b2b761f86f124cf161f61f26f2e17161f12d0b8c12c31ef2c31ef14bf4bf114b1adad42ba60001ff1e161f4b0e12d0b8c161f15d5d174fcc90f04b4fa0001ff2b0e91920001ff9761f4b9912d0b8c7161f95d5d9cc90f0181b8f9bf42bfa0001ff3e10a0001ff11fa0df112d10b8c1e15d5d11dcc90f1484d7f9bf167dfdd31efae31ef42b2cf2e41d4f0e40a0001ff02f44ea0df4170f2d40b8c410e45d5d4cc90f0181fbffbf12cf142bfa0001ff1e161fa10001ff12d0b8c1161f15d5d1cc1001966fd7f46c0001ff91f2b0e91761fd10001ff9a4fdf0141ef8241ef2d63f0b8c984f7161f95d5d9cc90f0097f90001ff61f24011df461f2b961f997161f0e7161f12d0b8c92c31ef2c31ef94bf4bf90fd42df 72))) (by decide +kernel)
def ZhH : List Zh := Zk Zd 512 9 (unB 76 0x4203030080a040087d01003030080a040087d24203030080a040087d00606038080a040087d00606118080a040087d006060101470040087d006060101556040087d0060601014080d0087dc0c0202858080d0087d006060101408090087d006060101408010907d006060101408010a07d00003030083204009b9010030300816040086d000030300816040086d 15)
def ZqI : List Nat := [926,73,14783041,15729614,12507136,1592,2982,67,2856,3364,3543,4093,2991,97,4079,1373]
set_option maxHeartbeats 0 in
lemma ZqJ : Zc Ze ZhH := capStepP ZqI (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 507 (unW 0x53f407d81fdd31ef5341ef03e4f4070fa5f080f80f01470f7c015f15f3d5f015fcbf0cccc070fcc70f5041ef7ccccc00818ec1070f353f11a5fa5f1180f8ec1a60001fffc1036b15fcbf3cccc01cc5041ef7ccccc100fb00fb3a5fa5f071fa5f080f37103015fcbf4bf4bf05041ef7c4341ef4341ef0c2f3341ef2341ef7d0832f0071fa5f03080f85f470001ff17fb1e0315fcbffbcc5041ef5041ef05041ef5041ef007ccccc0132f00eb0a5f0380f80f080f80f026f08b11ef1341ef0e015f15f3015fcbfcc5041ef3cccc00cccc0fbfb71fa5f080f1e030117015f03cbfcccc05041ef7ccccc00a5f380f383803303b0f33172f1e03315f0e3cc07ccccc71fa5fe10df80f881e08df8205df07403715f703cc5041ef7ccccc57f32f7c1e1fbb0c0a5f080ff60001ffef7df0341ef00205df72f79b1df07030015f1e03cc5041ef07ccccc06c2df70fbfb71fa5f380f6ba4fdff241ef8241ef15fbbbbcbf03ec01e3136bcc6b5041ef7ccccc30a5f380fcbf7cbf0cbf0cbf3e241ef15fd241efe1f15fcbfdd30319f01e3cc5041ef7ccccc30e08b0e02041ef00800580df1e01041ef0480808b0e053f3e00b0b0e01041ef00bc00cc0bafbaf2e0cc2e01818b0f1470f0e2b9b53f18f31efcb55f169ffc0e2b116b0b6f31ef55f5d5d2b1ccbafbaf1cccc11984849b0e2b19b0e818f31ef42b9b1070001ff140e2b910c140b116f31ef11bc19cc2bbafbaf9ba91df141cc12bf42df11 67))) (by decide +kernel)
def ZhI : List Zh := Zk Zd 512 9 (unB 67 0xc0c020a8100214801818040b020042900303008320400852c0c02028e008010a402006060101402dc80400c0c0202805b7003030080a0400c8900606010141c0413381804050701012264018180405020044ce06010140809008990060601014080118381804051701002307030080a040084860803030080aab0087d 15)
def ZqK : List Nat := [73,906,3998,926,16244248,522,3571,14783041,2982,32,3364,7925888,4093,4079,3381,67]
set_option maxHeartbeats 0 in
lemma ZqL : Zc Ze ZhI := capStepP ZqK (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 429 (unW 0x87f020001ff3d72f1e1df74fbc9dadf3b2c1edbe1f40d5f9d5f5b05b645b045be2f13d1174fbc13b2c1edbe1f1191f991f178f1933df4112b187f05b3d00819dffd1df74f5c5bbc1d8df3b2c0edb0dbe1f0091f6a0001ff91f6c00606c0e01ccb330f0dbe1f0c0c0e2df355f55f1b1b74f12cb3d93f0e1db11edb11fc155f55f1b1b74f12cb3d93f0e1db91fdb10edb91f11fc1007c003d4e049f004700d041ef0e03b084f84f2c2e024fa341ef7c0bb00bb0bc2e07c003b00bc1e0dd0e03d02fe0b0f72e03b6e0baf3e00c3d3d3e0dd34f9341ef8341ef93f3b0dd732f071e0baf0e0dd0e03d6e0b0f72e03b02c02c00fe0baf4e00c3d3d00dd34f9341ef8341ef93f3bdd786f070e02c02c6e0baf00e3f8483d4b0f3020df3020df020df34190f819b18f1fc433b020df3b184f84f91f9b385f3418f35cf33bb190f3ec1b0f1413b3190f31bb33d118181433b13bec69ffc3b13b84f84f91f15cfbbbb13bbcbf3b3bb3d390f5fc3b33b30f0141ef8241ef35cfbb90f26f30d1df41e3190f390f3b90fbb11e03d005e32c6e384f84f2c2e37341ef3bb33cbf3cc31ef0074f007c0093f93f3b336341ef3 54))) (by decide +kernel)
def ZhJ : List Zh := Zk Zd 512 9 (unB 72 0x1003030ac0405008521003030f80405008521003030087205008521003030085205008521003030084a0500852000801818040b008520003078180a04008520640030080a0400852062f030080a040085200031a8080a04008520003060080a04008528403038080a04008520610038080a04008520606238080a04008524203030a40a0400852 15)
def ZqM : List Nat := [906,4079,73,522,3571,16244248,926,3381,3998,7925888,521,2982,3993988,97,4093,4029]
set_option maxHeartbeats 0 in
lemma ZqN : Zc Ze ZhJ := capStepP ZqM (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 163 (unW 0x90fbccbab80fcaf90fbccbabbccbab80f8b11ef55fac31efbcd1fcbabbcfc90ff57df3bcbfc90f34f2e5f5d9dfcb3f21efabfc1e55f74f157fbccb3dab0e191f91f0e1fc13d25b27e1dfbc74f293f3b5b20a911efb83dfa911ef26422020281f25e1df1dd473df365b4e1df10cfb173df362ab23e1df5d9dfabbc93f3b20d5f9d5f0e26420022ab212abbc93f3b2191f991f0e2673df41e29dedf09c2fab62e1dffbc1fe3f36cb063fa60001ff036f57dfebcaf6a911ef81f573df 24))) (by decide +kernel)
def ZhK : List Zh := Zk Zd 512 9 (unB 72 0x606010142c38020520008018187c050085284080181804050085242080181804050085210180181804050085210310181804050085210031001804050085200031e81804050085210030801804050085210035901804050085200080183004050085210030303004050085200080301c04050085210030301c040500852000303150040500852 15)
def ZqO : List Nat := [906,1113,3381,926,3998,522,16250766,4093,2982,3994248,3571,521,3559,7925888,1302,3543]
set_option maxHeartbeats 0 in
lemma ZqP : Zc Ze ZhK := capStepP ZqO (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 108 (unW 0x1c15f30f7c86fdffbe1fe1f86fdfe1f84ffb24f84fbb12cbab0e180f00e19dedfad1ab9bf57dfe4f110eb0e1bce3fe5f26f0e1fbfb2fb3b200e2fc29141ef9be4fc1f1b341ef2212bcdd93f4e1fc134f2205f110e2dd222c26f1e2fc29dedf7e1df21fb1fbabfb080f63f63f010100 14))) (by decide +kernel)
def ZhL : List Zh := Zk Zd 512 9 (unB 71 0x18185605020340211a7030080a0406804231003030080a090084600062002810120108c18182e0502024021183038080a040480423060601014082a0084600062003014081208c18180e0202810241183030080a0406848230606010140809090460c0c02028101a3708c18180e0202810d011800181804150200517000303008160400c8e 15)
def ZqQ : List Nat := [3896,552,327,14113808,902,926,3381,7925888,4093,4063,4079,906,1113,4091,3364,2]
set_option maxHeartbeats 0 in
lemma ZqR : Zc Ze ZhL := capStepP ZqQ (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 224 (unW 0x2d31ef6141ef80fcb02f2c26fdf24f72f960001ff2cf1c80fcb24f5b2df37a0df1c0c1f1df80fcb6b24f692df6b4bfc1b1bfbdd00b0f1d0de1df2e072f809dfd4f40a60001ff1c080f34f24f06f20001ffbc2df01c75f80f0f1df35f23f124f00c57ff20001ff2f0001ff1c80fcb5b24f0dd5c110001ff9c2df31b1b7cfb65f71f80e06b7cd40001ff1e0459f80db5cfbb66c01cc2f5b80f3caf59fc1f8afdb61c80fcb02fcafd50001ff059f847df0b0001ffdb13f1c470001ff80f6b34f6b5bcaf72f060001ff59fc1f847df8cfdb61c80fcb39f02f0f21efd08df059fc1f847df84fdb5c1cc2f5b80f0f21ef59fc1f202dfdb65f31ef310001ff7cfbadce1df7c80f02f9dbc3fdbdb7c5b7c4c6df404db95b05b645b045b6f31ef17cfb180f9dbc3fdbdb1647df0e1db9178f1a33df41e1 39))) (by decide +kernel)
def ZhM : List Zh := Zk Zd 512 9 (unB 71 0x18180405278101a1188018800c050200423060f0301c0a0400846cc060601014080108c000c18020281002118303030040502004231006038080a04008460006060102c080108c000006060c810021183030080a6402004230606010153004008460c0c02028112a0108c400c0c0202834021183030080a340680423062003014080d00846 15)
def ZqS : List Nat := [906,926,522,3381,14113808,2852,4093,32,4091,4079,7925888,4063,3993988,3376,2983,1373]
set_option maxHeartbeats 0 in
lemma ZqT : Zc Ze ZhM := capStepP ZqS (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 148 (unW 0xcbe1f0e84f09a0df8eb9b8eccbdd6c6b42d31efc2f3f1df5b97f6783df0123febeb36bab936babeb6f1dfab11abebbc1140e191863df221127f1df5b134b2e63df38a0df0f1dfcb6b163df4b6bfce2f1eb8ab11abebbc1140e19178f2e187f5e09bec081e0ee1df7e04cf0e0ad00ad0ec0002f002f0e7f320df302fe1f0a4f320df390fbcebcb99cbfccbe1f5b2df32f1dfcb02fe1f072f960001ffec2df 20))) (by decide +kernel)
def ZeZ : List Zh := Zk Zd 512 9 (unB 67 0xc6a0202810032580183004050200649003120180405021a20060f0301408013458400e0202810026880181804050b010ed606038080a04009dac0c02028101a013b58180405020240276b030080a04068059d6060b814080900a3ac0c0202810120147400c0c02028b8081180181804051c01023606010142c0406846 15)
def ZmX : List Nat := [906,292,2852,926,522,3994248,3571,4093,2991,4063,3381,14113808,3364,1561,3993988,902]
set_option maxHeartbeats 0 in
lemma ZmY : Zc Ze ZeZ := capStepP ZmX (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 244 (unW 0x5af5af2fb2adbc3bdbc1f20ad5bdbdb92642000e25af5af2fb2adbc3b76f21ad192773df43e25af5af2c76f76fb28df76f7dad03d76ffb0ad2511ef76fbc3b8f21ef8f21ef2025af5af7dc2f5bbe9df3d2fbad5bad29511efbc23b2cad5b5b00e25af2c5b2c76f615f15f0fb33002df003b33b2ee1f3bbb2611ef02d0e3e1f3e1f5afc2f5b3caf2bf0f63df325afcb39f02fcafe1f01b2df2d2c10df035af75f34f5bcafe1f0020035afcb39f02f24fe1f8720df2d2c10df320df3ec31ef75f80f34f24fe1f400001ff6f20001ffbc2df25af75f34f5b24fe1f002003440001ff14fb330813b33b89f1df0711ef3b33b25f6b31ef30711ef65f7d0fb0039f0caf002f01bc3b3025f6b31ef015f3b1e1f39f02fa631efe1fbb 36))) (by decide +kernel)
def Zfa : List Zh := Zk Zd 512 9 (unB 67 0x1840040502024021280400c0c0202810bf003030080a040697ec0c02028101a012fc00c1e060381408228018180e02028104560f0301c0a040088ac0c0701014080111400c1e060281002378018182e05020046f0031a8080a04008de0060c0101408011bc00c0c020a8100237801818040b020046f61001014080d008de 15)
def ZmZ : List Nat := [906,522,2852,3571,926,3994248,32,2991,4093,4063,1113,521,7925888,16244248,3364,4079]
set_option maxHeartbeats 0 in
lemma Zna : Zc Ze Zfa := capStepP ZmZ (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 287 (unW 0x1c6b51fb24df51fc1f6d72df3aa0df11b1b0814b4b106b381e1cbc7f14bebfc3b13b036bc3f0b11b1b65f7d71f170dfcb85f174febbc93f3b05c02f402f035cc28dfc3f0be08df031ccb02f30fe1f03c28dfe08df031b1b7debc2f65b6671f26f6590df590df4590dfe3febbc9b457f3bddc3fc3f60b0bb0f5b1b1bc2f607deb1e64071f590df3590df590dfb0f9b126febbc3bddc3fc3f60b0b05f360b1cc2f470001ff30f24f6012df5b97f6783df21cc2f5b30f60324f0e0321b1b025b0ebbc23b5bc1f0e02020e021b1b080febbc3bc1f005b02020e021b1bad20adebbc3bc1f00ad0020e02408df3e021b1b22ebbc3b76f20192020242e287f081df302df02fbc3bc1f1e05b0e05b05be2f11ebbc3bc1f78f119142e11ccb39f02f2c51f2611efc1f3 37))) (by decide +kernel)
def Zfb : List Zh := Zk Zd 512 9 (unB 72 0x30305c0a040084aa003030080a040084a00031a8080a040084a0003060080a040084a0610038080a040084a1006038080a040084a0003030082a040084a00030300816040084a00030300832040084a06060101408700084a06060101408590084a300601014080d0084a06060101408920084a060601014083b0084a06200101408090084a 15)
def Znb : List Nat := [906,73,4079,2,3994248,3571,4093,926,2982,3998,1561,32,16244248,911,7925888,3364]
set_option maxHeartbeats 0 in
lemma Znc : Zc Ze Zfb := capStepP Znb (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 195 (unW 0x1b1b3d580f3b30f505b02645b5b05b42261df1c5b12dfa4fdf41b1b5b53b30f905b5b2645b005b421b1b513b30f915152973df41121121cc2f036ba0df1c5cb5cedf2511ef4b4b873df287f181df3da12df3b30f905b05b645b045b45be2f13d13b30f91178f1b33df4112b0e187f05b3d00819dfba0001ff5b3b30f00ee1df1e0606c0e046c1c3b30f44031ccb330fe1f00c360001ffeaf31c51f51fa4fdf30f67f37f02c1cd1f5b3b30f7c0e431c5b30fe1f06350001ff4d2df31cca0001ff1d1de5f30fde1df04408df4 26))) (by decide +kernel)
def Zfc : List Zh := Zk Zd 512 9 (unB 72 0x1003030080a09008ca0606010140809008caa003030080a0400a520018018186c050204a00270181804050204a00031201804050204a30030308c04050204a3003030d804050204a00030318804050204a000303008b0050204a3003030080a2e0204a0003030080a4f0204a0003030080a0e0204a3003030080a042c84a0003078180a040084a 15)
def Znd : List Nat := [906,4079,2,902,3571,3994248,4093,781,3999,926,1113,32,2991,3364,7925888,3993988]
set_option maxHeartbeats 0 in
lemma Zne : Zc Ze Zfc := capStepP Znd (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 230 (unW 0xca0df700001fff57dfcbe1f91fc1f91f6b4b7f0001ff1d3f81f6b34f6b5b30fc1fe1f622df91f0654d2df3361dff341ef87c167df9b0d5f7cd5f70f4e341efe341efc3f30f6c7c30fdb30f380fbb30f3b0f21ef3cafc341efc341efc3f59f7c07c0022dfdb0e3bb59f7c3b0b30b363fd341efd341ef3c3f7c02ddb0bb53b0b08f21ef8f21ef50b0b04b3df0bc341efe12df30f80f30fd1f1d0b1dc341ef6c30f6c30f80fcafc341efc341ef3c3f500dbbb3b8f21ef6c0063fc341efc341ef903c3f003bdb0bb3b0b6c0b6c0b063f0141efc341efbb30f3b30f3b86fdf0141ef0141ef7c03c3f0db3bbb05002dbf0d3fd3f57c00c3f0db3bbb0066f050e052f2c341efe1f30f02f63fd3fd3f7c7c7dbe9df5b71f5b59511ef53b505bc3fdbbb645b5b0205b42 37))) (by decide +kernel)
def Zfd : List Zh := Zk Zd 512 9 (unB 69 0xc0c02028101a1d8006060101408090ec606038080a04008763030080a04068043b1818040502024021d808803030080a04194018018180405020ca00181804050b01065000c18020281002328c0c0c010140801195006038080a04008ca30301c04050200465000c0c02058100232a00606010141a0119460601014080d008ca 15)
def Znf : List Nat := [906,902,3571,926,2,4063,3994248,1561,4093,552,3559,7925888,2991,66,16244248,1113]
set_option maxHeartbeats 0 in
lemma Zng : Zc Ze Zfd := capStepP Znf (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 275 (unW 0x1b1b65f7cfb13f71f370df370dfcb9174fab1d7c93f3b0e4f02f402f03370df0c13f0b67f17f31b1babdd7cfb75f64abab560df560dfec34f011d7c93f3b9dd64603560df6ab60be22df16f093df1af31cc2f5b30f60324f0e0361ccb02f30f24f03720df5bb0001ff031c75f34f5b6ab24f030ab6920001ff5d2df315f15f1b1bdb1db30fec16c7c30f5cf130f130fab3bbbbb30f0b10b163f1b1bdb30f6c7c30f5cf30f3130fab3b30f330f0b30b363f1b1b15f15f7cfb31dbdbab7c6c7c5cf3bab3bbb01e31b1b7cfbe4f1ab3b9922df15cf191f60001ff2c73df41121121c5bdbb22df4b24b3b73dfda0df1c422dfcb5cedf30f4b6ba73df21cc2f5b30fa22df205b0001ff36e2f17cfb1ab3b9db0e19178f1df0001ff4112b0e190f1cf57df97cbfb2df11ccb02f30f722df213f50e2df3 39))) (by decide +kernel)
def Zfe : List Zh := Zk Zd 512 9 (unB 69 0xca40202810a2018006060102c085100c0030300882042880600181c04050237403000c0c020a8114a018006060106408aa00d003030080a041e0050018180405020f00280200606010140848801003030080a040ec0180181804050207601380c0c02028103b000c0c0701014081d800606010142c040ec003030080a7702076 15)
def Znh : List Nat := [926,2856,2852,2991,16244248,4063,32,3571,1561,67,7925888,3364,4093,1113,902,906]
set_option maxHeartbeats 0 in
lemma Zni : Zc Ze Zfe := capStepP Znh (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 425 (unW 0xe141efe141ef1b1b20fcfcd1f0293f4020e00b0b2d0bbc00e2f44fc74fd1f41fc4d2f4d2f2b42d0bbc41e2f44fc74fd1f04fc40e0402d0bbc001b1b7d44f2071f0fcfc2fcfc39f1d93f23f90b40df205731ef02c0b0b2d0bbc993df00381df4d2f80f480f474f1d1d02f5c6df0e4470df0152df02f402f02d0b4bc05be91df025f4adad005f80f0819df80f474f41d1d45c6df0045c0460df04604025f0b0b00bc0e08189b106b09b1e1cb55f10cfc116b2d5d55f010196b2ddb15cf155f02c002c1e02c3e012c742df4e06b02d1e05d0e090f0e06b02d0db1e05cf1e090f0fa0df11b1b181881816c6b4382e1cb91042dffc1136b2d10b1ea0df11b1b0819b9b18106b4332f2e1cb91e4ffc1136b2d10b11b1b0030f0030f03330f330bcbc09f30f30f330f0b0b2d30b363f1b1b09b05f400b6f2e319b570001ff59f330b0b2d30b363f1b1bc2f607d1e64071fd80df3d80dfd80df66f8118f26f60b0b32f360b1b1b15f15f0330af0001ff1e033bb2611ef02d1e31b1b600001ff143319b0ec1033ece22dffc3bb2611eff2f2d0e3847df33 51))) (by decide +kernel)
def Zff : List Zh := Zk Zd 512 9 (unB 71 0x181804052f010120180018d40405024980300080181804051500600063d030080a2a00c00200c07010145401800183c0c05020a8030003080080a041500684060601014082a00cc00c0c0202810540183078180405020a8030624030080a04150060c200701014082a00c18185602028105401800400c0c0202aa0030003060080a0428806 15)
def Znj : List Nat := [906,3381,73,926,2,3994248,3571,552,2982,911,3364,7925888,357,3573,14113808,1367]
set_option maxHeartbeats 0 in
lemma Znk : Zc Ze Zff := capStepP Znj (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 282 (unW 0x1c910001ff6b026b34f06bbc2df24f0e1f01b1b3f9df275f24270f570f5c9df221d3b70f970f26420026dbf93df20255f55f1b1b5cb21d08fcb3d72fcb55f7ff7f77dbddcb8db7155f55f1b1bcb7cb35f35fcb21d3d35f3b2f7ff7f22db53fdb2255f55f1b1b23d29d01ef208fcbdd2cb2f7ff7f22db0c05fcbdb221b1bc2f5be9df3d20d0001ff29d01ef521d23b02d20001ff952dfdbc93df2021b1b330dfcb17f5c1d3b25f25f5c2d2d5c0ec1f5c2611ef5c2d31c281fba0001ff1d08f4d40001ff01ceb17fb6f30f01cc2f220d0001ff08f1d1d40720001ff01cc2f5ce52dfd73df01ce4f72f062df6c1f01cfb80fcb1d024c1f24f02cf41b1b74f4cb27c7c47c7c70fcb3d93f4cb4449f91fcb7cb7f7ff7f43b43b0db91fcb2d7cdb11b1b6b7c2249f6bd1f423b70f470f2e22d7cdb42 39))) (by decide +kernel)
def Zfg : List Zh := Zk Zd 512 9 (unB 70 0x3003038080a0404806183c0e020281012018624038080a0404806181c460202810120186062a0080a0404806181c2e020281012018607158080a0404806000c0c020a8101201900303008160404806000c0c02058101201800001808320404806181c04050b01012018606010145c0404806181c0405070101201860601014680404806 15)
def Znl : List Nat := [906,2991,32,3376,2982,3994248,2,4063,1113,926,3381,3364,7925888,14113792,4091,1561]
set_option maxHeartbeats 0 in
lemma Znm : Zc Ze Zfg := capStepP Znl (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 225 (unW 0x1ceb560001ff51f9a0001ff35f09930f01c7d7d2850001ff192df1d41d23f242702dfa3f1c2c660001ff97f51f892df23f0a63df76f51f01c7d14f82df1d1f23f16a3df1c00401c7d47d4e82df35f1d1d23f4e5f5a3df1c2c07d4d82df35f51f1d23f428e21ef24f087f481df32f4e9f2b0001ff34f041d07f9e3f64604152df651ffbf293df05b4b0dfe2f8d62dfd2f35fd2f43a3dfe2fb81dfe3f4662dfa2f34f78f11da2f9d2fd33df4d2fd2f2bd2ff62df51f2a3dfd2f6d2df187ff91df75f400760001ff809df0019f45c1d1d75f40e0425f2d0001ff5c75f40e0460df5c09bf0fe1df0e051f05ca631ef193df25f05c1c4a1df42c07cf72df123f10e1f01c0c1df01452f1c1d1df960001ff2c0520001ff35f51fdd0cad2df2c051f21c407c07c40 37))) (by decide +kernel)
def Zfh : List Zh := Zk Zd 512 9 (unB 71 0xc7a02028101201800199c040502024031003080080a0404806cc061001014080900c000c480202810120180018bc040502024034e03030080a040480600063501014080900c400c18020281012018001830040502024030003410080a040480600100701014080900c00cc0e02028101201a10181c040502024031003038080a0404806 15)
def Znn : List Nat := [906,3381,73,3364,3994248,552,3571,2982,67,4063,926,911,7925888,16244248,3559,3366]
set_option maxHeartbeats 0 in
lemma Zno : Zc Ze Zfh := capStepP Znn (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 284 (unW 0xd3fd3f1b1b2fb13b3b2213b23b220dbdb121b1bfb471f0e21d3b1e22c0db2ab0df1c8b0ff62df5c3b5c44fc1fc1f893df1c554b5c44fc1fc1f1b1b0dfb004a0001ff0bc1d93f3b0e9f058e21ef00bc01b1bfb75f5471f54a0001ff59b511d93f3b1e500dbbc51c257febeb260001ffbcf92852dfb6f659f24f01b1b2fb75f2425221d93f3b9260e2e5f420020dbbcea3df2028b0df1c24e62df23b24dbfa0001ff1b1b2fb75f2425221d93f3b92250001ff41e20dbbcca3df29d2df21b1b2fb3d3d005001d93f3b90e020e0dbbc0e0dd7b0df1b1bfb271fe9f0e216f225cedf23b1e22cdbdbf72df2ba3df28d2df1b1bfb271f2b1f5221d93f3b20e23f2223f22cdbbcaa3df27e0001ff23f1c81f4c50001ff1d7e0001ff223f4d22df9a3df6b0df1c4c62df23b23f1db8a3df 38))) (by decide +kernel)
def Zfi : List Zh := Zk Zd 512 9 (unB 71 0x400c0c021c8141201800400c0c0205824031003030080a1604806000606010145c0900c400c0c02028381201800181804051a0240300000183c0a040480600060f03014080900c000c1e0702810120180018402e05020240330030305c0a04048060006070b814080900c000c0c36028101201b301880040502024030003200080a0404806 15)
def Znp : List Nat := [906,2991,902,2,3998,3994248,3571,32,1113,3364,1561,327,7925888,4093,3993988,926]
set_option maxHeartbeats 0 in
lemma Znq : Zc Ze Zfi := capStepP Znp (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 360 (unW 0xfb0dfac31efb82dfd1f6b4cbfc0b0ceb0dfe2fc81df78f0e89b1d7c6b4a2f4a0001ffcb550001ffd2f8fca2f51f91f682df0b493df1cb0df5a1dff72df51f5535f7c3b7e1f893df81c1df57c45734f011d3b55fc591fd72df9f1df53bb0df2d1dfc72df54b72511ef693df0711efbafbafdd7c560001ff1e0cb0001ff34f001d7c3b060001ff850001ff002c847df0b0b000b00b03d3fd3f4525275f4ba0001ff421d4223b244f5275f475f22860df22c772df5475f75f2860df42a611ef393df44f562df2d3fd3f7c624262251d34f023b526422022c6623b3df202d3fd3f7c7c7d71fa40001ff220c521d1a2df0e23b23f50e2483df1e22c210001ff0b0b672df22b3df2cb0001ff1441ef1441efd3fd3f57c4230df80f841d3b44f5c44f5c76f76f2c76f8cadf5ca611ef5c44f5bd3f22c7c91f34f0291f2c30f76f0d3fd3f7c7c7d75f2471f280fe92df5235f221d3b15fdf52ac0e22c0b0b572df0b0b3df2ad2df0441ef0441ef57c4580f534f011d3b556466c35a911ef66fa3df503d3f554f40001ff41d1d23f44f0fedfa631efd3fd3f81f5475f5471f5c92df5435f511d3b25f25f525f25f55052c00ba631ef525f 55))) (by decide +kernel)
def Zfj : List Zh := Zk Zd 512 9 (unB 72 0x80184004050480696080181804050480642080181804050480688080181804050480610180181804050480600031e81804050480600080183004050480600000401c04050480600080181c04050480600031e81c04050480600080301c04050480610030308c04050480600030315004050480610030305c0405048061003030ac040504806 15)
def Znr : List Nat := [906,3901,2982,3571,3994248,4093,2,3366,3478,1113,521,7925888,3993988,97,522,327]
set_option maxHeartbeats 0 in
lemma Zns : Zc Ze Zfj := capStepP Znr (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 266 (unW 0xc3d0df1441ef1441efec37f54b70f48af530df530dfcb240001ff5cf92df0a11ef530dfc1f91fc1f76fc1f693df1fc0df5a4fd1f4ac0001ffcb042dfec0df5a4ff57df4ad0001ff708ff22dfd40001ffdc0df586fb0f882df51fcbe1fcc0df53b0001ffeb7f52dfacedfd3fd3f72027d43b0e2fc24b0b220cbc0dfb1f5270fd9f54a60001ff55cb525fc591fb92df0b5126f9c0df17fb60001ff9511ef27f70f85f22660001ffb1f2b1f22b1f201f216f26ffc22b1f2fe0001ff410001ff91fec2d82df0b0f1df2b1f593dfc72df01f20c8c0df18f5f90001ff542bf20e501f01f2501f5fc557f597f0b501fd3fd3fb1f527d32f2471f3b2201f201f2fc2fb892df0b201f0c6c0df34f4b024b29511ef270f282df0e2cb0e2fc24b291f0b223c0df5c9dff82df05d1f480f08f0bbafbafab5700ab70f0abab080f550e0ab0b002c0dfe82df549511ef480f08f8b11ef0b0b1c0dfd82df91f4a911ef80fcb724f 45))) (by decide +kernel)
def Zfk : List Zh := Zk Zd 512 9 (unB 69 0xc0c020a8101a018010060102c080d00d00303008160406806001818040b0203403000c0c020c8101a018c0c02028b8080d00c606010146804068063030080a640203403181804054b8101a018c0c0202b44080d00c0080181804054900600400c0c02028ec03000c0e020281076018010030305c0a0900c00801880040504806 15)
def Znt : List Nat := [906,3381,3364,1113,14113808,3571,4079,2982,2,521,7925888,32,2991,3998,926,4093]
set_option maxHeartbeats 0 in
lemma Znu : Zc Ze Zfk := capStepP Znt (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 287 (unW 0x87f581df65f7d46d0001ff08f9474f1d9dadf3b0752df404470df2c51f05b0c1e2f165f17d1cbd2f08fcbcb5cedf13bd2f6b12c1cb91ffd0dfe2fea2df3be2fd81df65f7d1b40001ffcb9174f1d93b78fd2f4d2f2bd2f2c51f1e2df187f0a1df65f81f13f7dadad13f039df270df819dfcbab2df474f5c1d1d5c1d8df3b05c645c005c2cfa0001ff51f06c1c3c1df23b13b1c17c3b17c3beb1c720dfebcbc10dfeb1c81f4cbd1fc10df47c401c81f720df56fdfcbd1fc10df7c2dfeb320df09b41b1b0427c7c47c6bad93f0e449fcb7274fc3b43b51f91f7c10ccd0df1b1b00e821d6b93fdd730df730dfcb7277fc7091f711b1b7d271f289a2df221d93f3b23f90e2022ce1f20a10df200c6d0df1b1b05d4f521d5493f860001ff5580f1d21ef72751f91ff92df774d0df41b1b1d4ccf541d41d46b93f44182df44809df5c4fc451f91f441f1df793df 42))) (by decide +kernel)
def Zfl : List Zh := Zk Zd 512 9 (unB 72 0x8803030080a04068064e03030080a04068060624030080a040680600031a8080a04068060008060080a04068061003060080a04068060003060080a04068060610038080a040680606062a0080a04068060606310080a040680606062e8080a04068060606010e40a04068060606011600a04068061006010a40a04068060606011700a0406806 15)
def Znv : List Nat := [906,3901,3364,902,14113808,4079,3571,67,32,3993988,2982,2991,7925888,73,3870,1561]
set_option maxHeartbeats 0 in
lemma Znw : Zc Ze Zfl := capStepP Znv (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 146 (unW 0xb90df22c82bf30f01f01f9913f59f2c01feb2dfbc0201f01f03f9df01f7d271f2925d9df1d93f3b2240022c0bbc020c17d271f122cb5cedf23b6b270f6b6b22c0b191f6b1e0df01fc40001ff3b201f7d271f29221d93f3b2240e22c0bbc8af22c8bc001f5c0280f3b2c81fcbbc02b6ff141ef2cbc02081f2d1f54400b81f720df3bcbcb2dfb6fb6f00b61f3b3b167df16b3f9df3f21ef5d9df5b00b0 20))) (by decide +kernel)
def Zfm : List Zh := Zk Zd 512 9 (unB 71 0xc0c54010141a0188018185602028340310030300872050680600100303008160d00c00200c02028581a01880181804050b034030606118080a1606806000606010145c0d00c400c0c020293c1a01800181804051a034030003078180a04068060006061b014080d00d08600c02028101a01880c018040502034030027030080a0406806 15)
def Znx : List Nat := [926,906,2991,2982,3994248,67,3571,3559,1113,1561,292,1822,3870,7925888,4093,3993988]
set_option maxHeartbeats 0 in
lemma Zny : Zc Ze Zfm := capStepP Znx (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 240 (unW 0x55f55f7abfb580f5052c0b190fbccbab80f724f55fac31efd1fcbfc0b1e55f74f9fd0001ff1dcb99c52dffc9bc90b14e31ef19a1df165f17d0e11c01ef2abcbcb7c5cedf13b76b115c11bbbb6b3e0df85ab7c3be1fbbbb360001ff7d1dc10dfd1f1debe1f847df90f4c1df65f7dfb571ab3b5fc58b2dfaf1df390f9eb86fdfbafbaf65f7debdd0001fffbc10dfc10df91ab7c3b420001ffeb0ebc10df2c847df0bb0f0bc10df0b847df847df3d3fd3f7d44f44fbe9df2fb13f25223b4244f044f2022c13f44f020441ef0441ef65f7dabfb580f51ab3b0546c35dd13f0390f2c720df2c81f2c7c30f59f61f55f2c22ceb2cab3b30f63f63f2441ef2441ef65f7debcd0001fffb720df720df91ab7c3bd5f8a0001ffd5feb0ebd5f720df2c032df0b3b2df0b720df59fd5f59f59f3 38))) (by decide +kernel)
def Zfn : List Zh := Zk Zd 512 9 (unB 71 0xc0e02028112601800400c0c02029c0033003030080a0438006001003030080a5900d080c0c0202810b201a7018180405022540300080c018040506806200620030080a0d00c400ca606010141a0180018f40c020283403100308018040506806001003060080a0d00c00200c07010141a01880181846020283403100303258040506806 15)
def Znz : List Nat := [906,3901,926,2982,2,3994248,3571,3350,3573,1113,3559,16242574,521,7925888,2991,1822]
set_option maxHeartbeats 0 in
lemma ZnA : Zc Ze Zfn := capStepP Znz (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 201 (unW 0x1e3341ef7dfb44f225f71ffb223f923ffb2ab1d93f3b23f923ffb2ab022cfbab0b51f05e0df41b1b3441ef74f42470f93f0e470f7ab7abf7f3b43b51fd5f0b11cd3fd3fec51fd5f02d5f2cab3b30f9208f0e991f77f7f7091f0b11c281f1c2df08f600df2d5f7d7c81cebeb9d5fd5f720dfeb350001ff59f51f79208feb0e9520001ffd5f951f92d01ef9159d01efe5fab2df78b11ef612df0b2234fad74f3b7fbfb27dfb3b22f7f22c51f0b29141ef5cd0001ff7620001ffc1f21d08f593f0e95f7f951f90b1229d01ef208fdd3e2f7f251f0ceb2df0b21d5abd1feb1d80feb0b08fab80f1eedf0b 30))) (by decide +kernel)
def Zfo : List Zh := Zk Zd 512 9 (unB 71 0x1380c0c02028d00801830301c04051a010030003030080b2a0200600060601014c80400c000c0c0202a60080183030080a344c010030003030080b290200600060601014bc0400c000c0c0202b7c080183030080a346f8100300030308c0ade0200600060601016500400c000c0c0202c9c0801800181846054b81003000801818040549806 15)
def ZnB : List Nat := [906,3364,2991,292,2852,4093,14113808,3376,4079,3381,4063,7925888,2,902,3993988,3571]
set_option maxHeartbeats 0 in
lemma ZnC : Zc Ze Zfo := capStepP ZnB (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 289 (unW 0x1f01f1320dfe7fa4f5b2df3a4fdfc2fe5f4163df01f212f90001ffc00001ff01f3dfb3ad2b51e07b35003dbaddb0e301fec2dffb320df320df350202f402f07b320df32d12dfec320df0365f01f7d3dfb5ad0202f402f07b51322cdbaddb03102fc10df01f0fb3ad121e07b32003dbaddb0e30c0fb00953060bc2df07b030fb0001ff024f3e0302408df00fb0ad9260207b0030db0addb0e0340400d041efd041ef01fad3dfb0ad02f0ad102ed1f224f0ad10d1f2d1fdd1df6c01fad3dfb0ad1e0336c07b0132dbc3fad0db0dbdb3db65f01f7d3dfb0ad00336c07b06b320dbc3fad0db0dbdb3db01f8c2df0fb0002f002ed1f0bb0e0d1fcc0001ff90923f921dad6b3d93f0e9adcb72702ffc751f0edb6baddb1 35))) (by decide +kernel)
def Zfp : List Zh := Zk Zd 512 9 (unB 71 0xc0c0202cb4080180018180405960100300030305c0a0e02006200606010141c0400d980c0c02028380801800181c040507010030003030080acd0200600060601014d80400c400c0c02029c40801800181c040538810030003030080a83020060c0c02028b9060400c000c0c0202cac080180018800c051a010030003030ac0a3402006 15)
def ZnD : List Nat := [906,1113,3364,4093,292,2982,3993988,3571,2,911,4079,14113808,4063,7925888,1561,3376]
set_option maxHeartbeats 0 in
lemma ZnE : Zc Ze Zfp := capStepP ZnD (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 309 (unW 0xd3fd3f01ffb32b002107b322fc363f1e365f01f7dfb2e07b023263f63f2c084f84f036d1df027ffb0050e0bc2df0e02050e0ef1df0e029e0df5d1df89b9b083d2df7702d0001ff6b0711ef4d1df9b7d2df055056b3d1df07decfb02c02c01f001f01f001f08d2df01f22c02c5022e025fb5703264507b5305cf1df050365f01f7dfb03060507b03d2df3230f3e038e0df220c00e27dbc1f7db7d9b20fb0c18df0001f0e001f01f001f02201f263f63f2c76f0e0dba10df0001fdb24fb27064207b223063f0d2df4cf02035c1df14552f65f01f7d01ffb060207b0201f3263f63f2c2e03ebe5ffb2cf0e047c07c408df04819dfcb0001ff7c07c540001ff04084f000be5f00b0b00b0b04441ef4441ef01feb0fb331ad7c07c49f6b2df07c07c3caf0f21ef3cafcaf3cafcaf3 38))) (by decide +kernel)
def Zfq : List Zh := Zk Zd 512 9 (unB 72 0x8403030080a2e020063003030080a2e020060610030080a2e0200606ac030080a2e020060606038080a2e020060606010a40a2e020060606010940a2e020061003030080a4f0200606064b0080a4f020060008030080a38020064203030080a38020061003030080a38020060606970080a38020060606118080a38020060606010145c3802006 15)
def ZnF : List Nat := [906,3559,2991,2982,3376,3994248,32,1113,1821,4093,3364,7925888,4063,16244248,4091,926]
set_option maxHeartbeats 0 in
lemma ZnG : Zc Ze Zfq := capStepP ZnF (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 144 (unW 0x1c8c2fad0565f565fdb1cec1dfeb0e8f0a4f8b2df30f386fdf1ccc1df0b0f9a0001ff9bfd72dfc1f01c9b01e5dbdbbb1c9c1dfc2f42210554b3df1c881f25f6beb10fceb1c7c1dfe5fad10adfcce0df1c8800e2df1ebcb7722dfa4fdf86fdf1c0320df7c2df0ebcff1dfbcae0df11b1b65f17d71f1126b15cb1cbcb201db6bcb1c581fdd2df7c1ebc632dfbe0df1c5cd2dfcb71c7d00ebc4cf1c7d15ebd1f1dab0001ff1c6c1df15 21))) (by decide +kernel)
def Zfr : List Zh := Zk Zd 512 9 (unB 71 0xc0c1702858080180018186c050b010030003030f80a1602006cc0606010142c0400d880c0c0202858080180018d404050b010030003060080a16020060c0c0c010142c0400c40180e02028580801830311c04050b010030003030082a16020060006060102c2c0400c000c0c02029dc08018001818040597810030003030d80a2e02006 15)
def ZnH : List Nat := [906,4063,926,73,32,3376,2982,2991,3994248,3364,4093,67,4079,7925888,16244248,2852]
set_option maxHeartbeats 0 in
lemma ZnI : Zc Ze Zfr := capStepP ZnH (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 282 (unW 0x1b1b803d0050e0400bb048c0e1f201b1b803d3050e06c33bb038c3e1f335441ef5441ef7b1df03d30fd2df0e06c33700324f038c3e1f331c8123f055bbbbe1f1c5b1df09bed2df073a4fdfe1f1b1b804005021e0bb008c0e1f201b1b3b1df14115121421bb7b3df18c1e1f211c2b1df408df412028b3df0e1fde0df1c1b1df2c22f72df76b3df867df1c0b1df3b2c058c2dfbbe1f87f4fa1df03d40dd2df2e04bb008c4e1f40e2f1ea1df13d11a4f11d2df1411bb5b3df18c1e1f111b1bdb1df1eb4331002107b3bb0001ffe72dffc3bbf2f338c2e3847df331b1be60001ff47e07b032bb0e08c00343bc4bc1b1b0d1df13d3150516c33556c3dbc3f38cdb3dbdb3dbdb3 33))) (by decide +kernel)
def Zfs : List Zh := Zk Zd 512 9 (unB 69 0x140060601104080180000303008820400c0080181804190200600183c0c070e01003000c0c0701070080180060601064d60400c000018082a1e0200600181804150f01003002006020584c08018000030102c260400d00303008161302006001818040b0981003000c0c0205abc080180060f030142c0400c60f0301c0a1602006 15)
def ZnJ : List Nat := [911,73,4093,2856,3381,552,3994248,926,2,4063,2982,906,14113792,7925888,3571,4079]
set_option maxHeartbeats 0 in
lemma ZnK : Zc Ze Zfs := capStepP ZnJ (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 422 (unW 0x461df4e2f40848903df4003dab2e4ab0dbdb222df70fdbe2fd91df0e8f4fb03d0ab04908ae2df404d2f0abd2f404400b0001ff2e0dbbe1df0d2f0f0df487f4005f44b4b644046b3d401c0001ff1e4819dfcb9b0001ff4182df4b44fc40dbdb6c6bb9fdbcb0001ff5d31ef3a1df6fbc2f65b3d607f67f44afdf2df6b8f4dc0001ff2c53f6402df6ef2df5bdb87f2a1dfc2f606fb3d0e64007f67f44af6cf2dfb8f42e0001ff62c605b2d0001ffdb1a1df065f780dffb3d03e6df1e0819df0e060780df04b8f780df452df45c2c00db009b681df4fb190df494190df49cb0001ff190df4ab07f4dd0001ff2e4ab4cf9a12df4190df9f2df4db9b07fe7f47d0001ff781df07f68f2dffb3d3d46557df0409090df6460419f4ec0001ff6302df0db05bfe0df1391df1146b148e2df4abcb91fc1abf0fab1dbdb16b1db1ecf81df4fb05f1910c49470001ff16f4ab7b0001ff1ad0001ff140e1abdcf914132f1db1ce2df0e1ee0df191df122f0f0001ff408df557df41f4cb082dfa2fdb9be81df99bfb3d3d405f557df78f1720001ff941fcc0001ff466fef0001ff1662df1d2f72f1360001ffdbba0001ff18f31ef44fb3dab08843f01ef414aaf4ab4e2dfabab180f141dbdb80f411b1bbb1df0fb3d4400507c47c02d2df1e01e51f451f84f400e1f201cab1dfc2f2c7c20251f51f2cab3df0e1f 63))) (by decide +kernel)
def Zft : List Zh := Zk Zd 512 9 (unB 69 0x60c0102c0801a0060606008160400c00303030040b020060040180e020581003400c0c070102c080180060603808160400c003034c0040b0200600181846020581003000c0c2b0102c0801800606010e4160400d00303008520b0200600181804290581003400c0c021282c080180060601094160400c00303009600b02006 15)
def ZnL : List Nat := [2861,4093,2856,32,333,3994248,3364,4063,2,3381,3571,926,2982,1565,14113792,7925888]
set_option maxHeartbeats 0 in
lemma ZnM : Zc Ze Zft := capStepP ZnL (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 331 (unW 0xe2f79f9e7f4750001fffa0001ff45e0001ff1a5f9122f22f1410c0001ff1e62df1411912da23df140e1bb116f0dfe2f1623df41f408df4a5fcb582dfa2fe2f891df966f941f3d3d4350001ffecda0001ff4413dfa5f122f2b22f1e62df1d2f570001ff1633df1bbdd5f0dfe2f791df78f16f7d3d650001ff0d0001ff6bce0001ff41f9bb9ffbfcbb52dfd2ffc41f2c823df6bbb0e1df4f0dfe2fae0001ff23f4a5f8b0001ff8bfc52dfe2f691dfc2f978f7d3d250001ffb0fda0001ff40cf41fa5ffe2df2b41f41fc62df1d2f2c9cf16f1bbe2f112b18323df1eb4a5f3f21ef13f01ef4112b7ca5f2d1102df0e16b31efbbe2f11819beb4a5f1180f80f111d1dd1f411d2d0e1bb1de2f449b432f43da5f4180f80f411412d24f41bbe2f443d4aaf4413dfa5f412b41142d141bb2f0dfe2f913dfeb167df25fa5fcbfce2f591df65f81f943d25f78f25f4a0001ff6ba5fe40001ffeb2baaf6beb1d2f2c2deb023df1bb1f0dfe2f89be5f1413df6ba5f3f21efcbfce2f491dfece5f78f498afa5f32f3f21ef3f21ef1640001ff39f1d2f2de13df1bbd71df1e2f13d12b18811c9f41084f2df16b31ef12b0bb2d647df11bb 55))) (by decide +kernel)
def Zfu : List Zh := Zk Zd 512 9 (unB 69 0xc0c0269854080180100303008920400c0000181804490200604c80c0c020581003010806060102c080180960303008160400c02101818040b0200602200c0c020581003006006060102c080180062003008160400c00398818040b0200600194c0c020581003400c20060102c080180061003008160400c00801830040b02006 15)
def ZnN : List Nat := [3901,2852,4093,3376,4079,16244248,1592,906,1113,2,7925888,777,3543,3364,97,926]
set_option maxHeartbeats 0 in
lemma ZnO : Zc Ze Zfu := capStepP ZnN (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 363 (unW 0xc71df087f40901d0001ff0e0610df008c8c70f08c9f2df046b31ef8c70f02f048c45cf5cf0b40bbcf0df15141ef10818743df1070f02b2b0e1cb91950001ffebfc1016b0b8cbb15141efbe01310001ff00eb6e00b08c00bb00e2f178f1adad4174f78feb74f74f110b8cbb74fe2f9c2f978f4adadb60001ff1991d2feb910b8cbbe2f1181033df7deb4111d1debfc1d1142df0e10b8cbb1de2f4484e23df7d81f9441c40df4470f441470f02f4832df41d5f40b8cbbc90df1e2f118137f118f1470f151f51feb51f51fbbbb6bbb0b8c1bb1e2f9927f4ebeb260001ffd5f1991d2feb30f9163f0b8c984fe2f44db0001ff4e5f78f41bf2df1e411e4acf410b0b5f1df8cbbe2f112b1adad40557df78f13f21ef12bebd611ef110b8cbbe2f11733df1439f13b3b1174f34f78f1eb74f74f110b8cbb74f9f0dfe2f19b05fec823dfcbacf682dfc3fc3fc1fe2fb91df9fba4ffb27f4d9f2d132f1f2df1d2ff62dfebc3fc1f78f10b8cc3f5b3df7f0df1e141efe141efe2f1623df1470f411cb91582dfebfc0e16b0b8cbb1 50))) (by decide +kernel)
def Zfv : List Zh := Zk Zd 512 9 (unB 69 0x400c180212814080180060c010940a0400c008038084a050200680181c04250281003400c0c02328140801a0060c011940a0400c00306008ca050200600183c0c730281003400c0c0239814080180100303009520400c0080181804560200600400c0c020a8100300600606010540801800606038082a0400c0030300a641502006 15)
def ZnP : List Nat := [3901,906,2852,4093,3364,3994248,3376,521,1113,97,4063,926,2,7925888,16244248,4091]
set_option maxHeartbeats 0 in
lemma ZnQ : Zc Ze Zfv := capStepP ZnP (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 302 (unW 0x601df1c2adade5f126b1a30001ffcbfc1b1b0ade5f249261e2ad2239feb22fb2dad0bd53df2bbdd501df1b1b7dad1e271fa30001ff2ad22eb0efc22fbad0bc53dfbb2401df1cadad44f023f4513df2fc201df1c226b413dfcbfc101df1c2e5f6b830001ffcbfc1b1b0e5f2491e239feb22fb2d0bb53df2bb1b1b7d44f44fbe9df271f60e09511efeb220fb644f00bb001df1c2213dfcbfcff0df1e2f10353df14b4b106b02b2b0e1cb914bebfc1016b2d0bbb1ef0df187f11818053df146b12b2b0e1cb91a82dfebfc0e16b2d0bbb1df0df487f40848d43df4044c40df1e408f94982df02ffc405b70f2d0bbb1e1df87f90e0c43df0e09901c2df02f30f902d63f0b984f87f981dfc2f607d0e64007fb20001ff4090dfd43dfc9f4752df02ffb605b0bbbb71df487f4490b43df07f4404d611ef9dadf07f02ffc5c6df44fb2d0b05bbb9dadf 41))) (by decide +kernel)
def Zfw : List Zh := Zk Zd 512 9 (unB 71 0x181818021c8140801880301c04390281003002101818b00502006200606011600a0400d880c0c02998140801a101818a82902810036203030085205020060c7a06010a40a0400c400c1802148140801800183004290281003100603808520502006200606011700a0400c000c0e022e0140801800183c0e2502810036203030084a0502006 15)
def ZnR : List Nat := [3901,906,4093,926,2,3993988,3376,902,1561,14113792,4079,32,7925888,4063,73,4091]
set_option maxHeartbeats 0 in
lemma ZnS : Zc Ze Zfw := capStepP ZnR (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 196 (unW 0x408df44240db0b311df81f26bb82dfcbfc0be141efe141ef0981f7c81f081f07cc43df9081f07c04c2df81fab02f7c0981f981f63f00b0b7c084f211dfdb0001ff0106ba13dfcbabfcfc6ca4fdf0b991f2141ef167df81fab81fab1eedf6a911efd3f6b581f103b35ffce01df167dfb30001ffcbabfc6b81f945ab5271f5256bab122c0be53df1bb89511ef23f46b5cbfcc01df8db0001ff0106bab340001ffcbab7cfcc1f0b7c7c7d6ab3e9df606ab71f0e0553dfab7c02cab00b00b0e141efe141ef7c7c7d3e9df6262244f71f644f0e244f222c644f26dbbbab227ce5f5b091fdbdb 29))) (by decide +kernel)
def Zfx : List Zh := Zk Zd 512 9 (unB 71 0xc0e5d010140801800181a6a020281003100303200040502006000607400080a0400c000c0d34010140801b1018187c020281003000303360040502006200606011fc0a0400c000c0e023f8140801800400c0c430281003000001818860502006009603030e40a0400c008406061c8140801800181846390281003000306008720502006 15)
def ZnT : List Nat := [906,3901,3494,4093,73,2,3993988,3571,32,2982,14113792,926,521,4063,7925888,4079]
set_option maxHeartbeats 0 in
lemma ZnU : Zc Ze Zfx := capStepP ZnT (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 337 (unW 0xf141eff141ef2c02c07d6071f00c53dfab23b2cc1fc1f0c1f065f307d3d36c3071f07b06bab123b0030bb711df22026be5f3d820001ffcbab73bc18df2e07d6203d071f002ab23b2c0e0bb65f7d3d323071f07b06bab223b2c0030bb600df06c600df091f80f0b26fdf36c00573df3d36c3007b049fab00eb3b030b0beb84f511df523feb106bc13df3bcbabfc3beb81f63e9df63e9df63e9df671f049f3b023fabeb03b2c0b0beb0bb411df10818db0001ff106b3d0b13df1e1cb91ab4e0001ffabfc3b13b0822df11bbbb6bbb0b1bb11e03d6e01ee0001ff0ab1e03b00bb00bb000b1e0bb006441ef6441ef3d181febeb81f449f181f11d1fd1f81fd1fd1fabd1fd1f7cd1fd1f3b32f1181f1bbd1fe141efe141ef3d481f81f081f049f481f00181fab7c3b932df4081f0bb13dabeb0049f80f00ed1fabd1fd1f0d1fd1f3b0b0b00bbd1f0e4542449f24ab1123b0b0b141bb 43))) (by decide +kernel)
def Zfy : List Zh := Zk Zd 512 9 (unB 71 0x400c0c81010140801800181d020202810030003033840405020060c0c54708080a0400c000c0d37010140801b301818560202810036203030ac04050200600060c158080a0400c1818182b010140801880301c560202810030003034d8040502006200606310080a0400c400c0c740101408018303380e8020281003100303174040502006 15)
def ZnV : List Nat := [906,73,3901,4093,3364,3994248,292,3376,2,521,4063,926,902,7925888,16244248,3571]
set_option maxHeartbeats 0 in
lemma ZnW : Zc Ze Zfy := capStepP ZnV (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 214 (unW 0xc11df1c22102408df4123df08f71b1b3e9df626227c7c7d62420fb2e22c000bbb1b1b2727c3d3d06200fb07b3e030bbbbaf1c0408df401b1b65f7c7c7d3d6240fb27b22022c6030bbb1c423f06c6b2d4408df24f1c06c6c4caf1b1b454244fb42449f1212d24f41bb1c4202408df424fb11df1c2c26b7dfbd82dfcb224f0e0001ff6c1b1b400243d36c30fb47b6c49f1012d0324f6c1bba11df1cbcf06c6b2d023dfcb76ca4fdf911df1c52d167df1f13dfcb70e0001ff1c6b2d81f16c811df1c8bcf06c6b2de5fe13dfcb7c3fc3f 26))) (by decide +kernel)
def Zfz : List Zh := Zk Zd 512 9 (unB 71 0xc182301014080183030304602028100310060388c040502006000606680080a0400c18180e5401014080180018199e02028100300080311c040502006200606238080a0400cc00c0c4701014080183034ec8e02028100306062a11c040502006cc06060b8080a0400c000c0d3a010140801800181a720202810030003034e0040502006 15)
def ZnX : List Nat := [906,3901,3364,4093,292,14113808,2982,3376,1113,3993988,4079,4063,521,522,7925888,3571]
set_option maxHeartbeats 0 in
lemma ZnY : Zc Ze Zfz := capStepP ZnX (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 222 (unW 0x1f1512eb4fb1211d1f4210b0b110bbb121044d1f0be11df01f7d01f22e5ffb350001ff08f1cedf0b01f1600eb2e0fb07b00cb2df01eedf0e0bbbb00b0b300b0bb0c2f201f21245501f3600eb00ebeb0fb07b1e0bcbc0e12df63f00b0b300b084f61f165f1216bfb1fb115cbcb2cb12c6b0bbbcbd11df501f223dfcb701f2ceb30f0b2ceb515423f405406bbcbc0b0b576005ad6500fb07b049f00ebbc030b0bebbb01f2b21e0fb07b021e030bbb065f01f027d40fb27b2202bc2c030bbb 24))) (by decide +kernel)
def ZfA : List Zh := Zk Zd 512 9 (unB 72 0x270301c04050200600310301c040502006a0030301c0405020064e030301c04050200662030301c040502006100f0301c04050200610240301c04050200606570301c04050200600031a81c04050200600080601c04050200610030601c04050200600030601c04050200600030338004050200666030308c04050200662030308c040502006 15)
def ZnZ : List Nat := [906,3901,2982,3376,3573,3994248,926,32,522,521,4063,7925888,73,16244248,2991,357]
set_option maxHeartbeats 0 in
lemma Zoa : Zc Ze ZfA := capStepP ZnZ (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 216 (unW 0x1b1bc2f007deb00d9f1e0163dfc9fd9f7ca32df0300b8c01b1bc2f907d3d2291f2e2563df30b8c661df1c223f4803df1ebc1c00ebebb6f659f1c09b83df421df1c7d27d29511efbe0001ff2192df08f8b11efb02df0b321df1c4b22b0001ffe52df2511ef1c0c2f02783df6202df1b1b3e9df627d206240202e20020b8cdd221df1b1b7d0e26b240001ff22b1f22cb22f7f2463df6b0b8c2121df1c23f4120001ff2551b1b23f927d208cf245e20a63df20b8c971df11b1bab2b00ab2ab3dab1017b15ab5abf7f12d0318c11cab123f10539fabebeb44ff7f5c9dfd1f0b1cab10f53dfabebebf7fd1f0b 30))) (by decide +kernel)
def ZfB : List Zh := Zk Zd 512 9 (unB 72 0x3032b40405020066203032c40405020060003032c404050200600e20181c04050200600330181c04050200684031e81c04050200600080801c04050200610030801c040502006063d0801c04050200696080301c04050200642080301c04050200688080301c04050200600330301c04050200600500301c04050200610180301c040502006 15)
def Zob : List Nat := [906,3901,2852,4093,3376,3994248,926,2,97,1561,4063,73,16244248,7925888,2974,911]
set_option maxHeartbeats 0 in
lemma Zoc : Zc Ze ZfB := capStepP Zob (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 234 (unW 0x1b1b030e0620e07b00e2ebfb0030b8cdb1c926a0001ff1b1b9303d2624027b0e20ebfb663df030b8c3341ef3341ef0044f625fab93e9dfab923e9df39fabeb002dab0b8c3341ef3341ef0544f525fab99ab92239fabeb092dab0b8c3341ef1c2c2feb44f3b2c2f35fdde21df1b1bfb66ffb7d550001ff8d0001ff6b71fef0001ffc30dfc30dfdc0001ff4b2cbd52df5cebfcc30dffb6b0b8c6b3df2e1dfd21df1cbb0001ff44fae0001ffb8f8c0001ff8d3f1c4b2eb44f3b2062df821df1c27d81f053df7d2d0001ffcb342df721df1c7d027d81fd43df7d29d0001ff08f03fd90df621df1c237f743df392dfcb30f1b1b027d3d226b71f2e2ebfb4b6b0b8cdd761df1b1b027d3d02071f903df000e2167dffb070f0b8c521df1c2eb23b0001fff52df30f63f 37))) (by decide +kernel)
def ZfC : List Zh := Zk Zd 512 9 (unB 72 0x30803004050200610031d03004050200600031d030040502006960303030040502006420303030040502006880303030040502006300303030040502006062803030040502006063a03030040502006005001948040502006000001948040502006a003031480405020060003031480405020061003032080405020064e03032b4040502006 15)
def Zod : List Nat := [906,3901,4093,2852,3376,3994248,2,3998,1113,97,521,4079,7925888,16244248,926,552]
set_option maxHeartbeats 0 in
lemma Zoe : Zc Ze ZfC := capStepP Zod (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 237 (unW 0x1b1b9504350001ffb40001ff2d2d30dfd30df120eb0ec1f30b8cc1f8b3df240001ff371df1c19b53fab0001ffff0001ffcb16f2f0001ff922df76f8171df1b1b9504250001ffb40001ff2d2c70dfc70df120eb576f210b8cc70df6e0001ff1c1281f44153df1d1d442df1c424081f44e43dfd32dfe90df1c1237f49c0001ff51f51fbbbb1c92c18df0291febb6f30f63f63f1c42422ff2df92f0b071df1c4b2a83df22961df41b1b24004ab0b03df2e422ab02f0322dfd5f0b8cbb1b1b9240183df4ab0090b40df200422ab2eb4002050200b08c00bb02861df1c0204a03df1b1b021e0621e07b000e2eb0e030b8cbb331df1c223f0291f2923df2571c0d5fd5f0ebebb6fc32df59f63f 34))) (by decide +kernel)
def ZfD : List Zh := Zk Zd 512 9 (unB 69 0x200666010140801800003330080a0400d0030319804050200604c80c180202810030108060c010140801809603060080a0400c0210183004050200602200c1802028100300cc060c010140801803003060080a0400c003100300405020060018a018020281003000ca60c01014080180063d060080a0400d00308030040502006 15)
def Zof : List Nat := [906,3901,4093,2852,3376,3478,3994248,926,2,521,1113,1576,3559,16244248,7925888,97]
set_option maxHeartbeats 0 in
lemma Zog : Zc Ze ZfD := capStepP Zof (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 372 (unW 0x931df11b1b0ebf1221070f0d23df1e1cb92ab5abebfc10191f0b8cbb11b1bae0120ab0eb6e00b08c00bb00831df1c022022950001ffcb571b1b1adad44280e10e34fabeb34f34f11c18df0b8cbb34f1b1b04adad544f525f29912abeb91c18dfab0b8cbb1b1beb42253df1e10e1dabebfc1d1542df1191f10b8cbb1d1b1b4b40df4270f81f9442f43df4470f441270fab02f4e32df41d5f40b8cbbf90df11b1b137f1470f4218f0e10e51fabeb51f51fbbbb0b8c1bb11b1b23f924570f44f525f20e9122abeb9191fab0b8cbb1b1b9291f4ebeb250001ffd5f583df29025df91291fabeb30f9163f0b8c984f1b1b4525f4402303df0e4809df12044faf4125f0b0b7f1df8cbb1b1b4525f45e5f242003df0e424124424e8f4125f40b0b6f1df8cbb1b1b127d10e23b3b220e34f0eb34f34f120b8cbb34fd3fd3f1b1b12ebeb10e23b3b0e235f22ebfc2120b8cbb2631df1c19bbcf4b44fb23dfcbba2df4bc1fc1f 45))) (by decide +kernel)
def ZfE : List Zh := Zk Zd 512 9 (unB 71 0x400c7e0601014080180018fc0c0202810031003120180405020060c7a24030080a0400c00205e0601014080188018bc0c02028100306e317818040502006000657030080a0400d880d64060101408018001cf00c0202810030008019d40405020062006063a8080a0400c00200635010140801800c00c6a0202810031003030d4040502006 15)
def Zoh : List Nat := [906,3901,902,4079,3376,3573,3993988,4063,521,16244248,32,522,73,926,7925888,2852]
set_option maxHeartbeats 0 in
lemma Zoi : Zc Ze ZfE := capStepP Zoh (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 258 (unW 0xb40001ff771df4b05feaf14533dfcb7a92df8571df7009f3ebf260001ff26983df403d2d7bf30dff30df10472df0310b8c9b3df7bf086f4b4cf6f0001ff8af7fe0001ffa22df2511efd3f02a63df3b2892df2dd041df0160001ff27d5d0001ff6b3d2d71f333dfe30dfe30dfcb524a0001ff4b372dff7fe30df06b0b8cbb4e1dff31df54233df575e61df4b543b5530306783df1e07b0e0123d0001ffd7f03c02df3000b8c0e01e23d303262403d2d7b0e202030b8c2d31df11ebf122146b4ab2133df1e1cb92ab5abf7f0e16b0b8cbb1c31df122122408df4033dfcb57b31df44b40df4224044ab0f23df1e408f92ab5abf7f405b70f0b8cbb3e1df022c002cb6fab002c0022cab30f9063f0b8c084fa31df022102e5f4e23df08f57 36))) (by decide +kernel)
def ZfF : List Zh := Zk Zd 512 9 (unB 71 0x4f806060101408018001b900c0202810036203100180405020060006cc030080a0400c0020800601014080188019000c02028100306e4200180405020060006e3030080a0400d880ca60601014080198018f40c020281003000833818040502006200667030080a0400c000e7a06010140801b1018400c02028100310031d018040502006 15)
def Zoj : List Nat := [906,1113,3381,926,4063,4093,3994248,521,3376,902,32,2,4079,7925888,11983360,2852]
set_option maxHeartbeats 0 in
lemma Zok : Zc Ze ZfF := capStepP Zoj (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 262 (unW 0x1b1b3e0ab7b0e32b22ab0e38c84fc61df11b1b2b00ebf1202f1039f7b410001ff0e1535f4b1fc1038cbb11c08ee0001ff4e5f403df3d61df41b1b400ebf4246440adad47bbf2df0e449f1044038f1df8cbb641df41b1b042446b471f0e4cb52c92df4b4fc42c6b8cbb5e1df741df1c5167df4833df575b61df1c4581f4603df55ba0001ff11b1b2b00ebf121039f7b3b3b11535f4b1fc1038cbb11c0223b74f74f34f1c022c93b22c35f30f63f0c11b1b0227d02f6b39f71f122cb2235f22fc22c6b8cbb2541df1c202f640001ff2735f1b1b0e0b40df20620e07b3b3b001e2038cbb7441ef1c0817f8563dfc3fc3fc1ff40001ff471df1c04b4bc70dfeaf1633dfcb70f0001ffb22df6b76f 34))) (by decide +kernel)
def ZfG : List Zh := Zk Zd 512 9 (unB 65 0x8406063101408018060603d180a0400c08018187c05020060c00c0c3e02810030c406061f014080180606038f80a0400c9001818040502006a280c0c0202810035100606010140801a8603030080a0400d4201818040502006a080c0c0202810032b80606010140801a8003030080a0400d3f01818040502006 15)
def Zol : List Nat := [906,3901,2852,4093,3364,3376,2,3993988,1113,926,4063,521,16244248,7925888,902,2991]
set_option maxHeartbeats 0 in
lemma Zom : Zc Ze ZfG := capStepP Zol (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 356 (unW 0xb6f81fb6f81f681f2d02db6f81f03b081f02fb6f81f581f2d8c0c2f607dfb2624271ffb2322fb0e22cfb60368cb41df10db0001ff12216c6b3933df1e1cb72741036b2d0b8c1002c06c2c332c3022c30f332d0b8c3022600df6c6c1e31220e32d0b8cc2f607dfb2624271ffb2322fb0e22cfb6030b8c0a0df10e7f12ccf10106b47b643df2e1cb91692dffc10313bbbb6b2d10b8c111a0df408bf43e0167df0e07b543df41e012402f0343bbbb70f2d00b8c0f51df40ebf422406b7bd03df1e42b0202f036b2d0b8c0c90ebf9223f92406b25f7b0e92b0239f036b2d0b8c161df40bd0001ff422600df091f7bc20001ff1e42b0202f0370f2d0b8c0b40df9023f91e025f7b0e02b2239f0370f2d0b8c0211f600df091fb6f7b1e3101b2df1e359f332d30b8c34e07b0e3ad1220e32dad0b8c0224091f7b0e32b020e32d0b8c 40))) (by decide +kernel)
def ZfH : List Zh := Zk Zd 512 9 (unB 70 0x8078180e0502006400c1e06038140801b003078180e0502006183c48060381408018003078d40e0502006002006060b81408018033018182e0502006006006060b814080180030301c2e0502006000c0c076c8140801802701818560502006002006062501408018008018186c0502006006006061b014080180030301c6c0502006 15)
def Zon : List Nat := [906,73,3901,3581,3376,926,3993988,2982,2,521,16244248,3364,7925888,4063,552,2991]
set_option maxHeartbeats 0 in
lemma Zoo : Zc Ze ZfH := capStepP Zon (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 291 (unW 0xdd151dffb023d271f3c0001ffdd0001ff0e20a2df229d01ef0e22ce02df083df9511ef8c2051df223f930001ff255eb6c18df30f2cc2f62fb3e9df6271f64e22c66683df28ce41df401c0001ff4220e43d0f30001ff1e41d21ef7274405b6b44f0b8c7085215fdf524553d3d44f00e542244f05b6b44f0b8c002c0ebebb6f2c3d002c0022c30f5044f0b8c0c2f60fb3d2624271f202e22c6020b8cc2f62fb3d2624271f4e22c6d73df20b8c3d0ebeb0ebeb0049f0e313b2df7c24f24f324f24f32d8c3d41df11818bcf16c6b3d3df0001ff1e1cbacf1d92df41136b2d18c1c41df10815db0001ff16c6b3d39f0001ff1e1cb51541036b2d18c11e0ebeb6c03d1e3016f2b2df30f332d38c3c2f60fb3d0e646c71f535873df515060368c 36))) (by decide +kernel)
def ZfI : List Zh := Zk Zd 512 9 (unB 71 0x1080c0c02028380809800181c040507010130027018800c0502006001003140180a0400c0020060f030140801800c00c1e0602810030003078f40c050200600060f120180a0400c000d422f030140801800400c500c02810030000018a0180502006200628030300a0400c000c5006060140801802100c1e0702810030003078400e0502006 15)
def Zop : List Nat := [906,3901,2852,4085,3376,3994248,1113,926,2,4063,521,32,4079,7925888,16244248,902]
set_option maxHeartbeats 0 in
lemma Zoq : Zc Ze ZfI := capStepP Zop (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 375 (unW 0x1cdbfab27d81f650dfecf83df1d34f1de1ff2f27df2fd611ef1b1bdbf7d1df7ddd2650dfab71fab22c0ab0bd611efb60001ff5235f22ab1d93f51f51fbbdd522e4f22ab2aba4f5a3df20d611ef0d611ef21b1b1e0819df01d0001ff0e04cb0001ff8d0001ff6b6f059f022df0e063f8c084f551df41b1b1e4d70df42242443df2e4cb5243a2df50e45b6b48cbb8e1df451df41b1b0e401c0001ff42240343df2e49d01ef5242a2df54405b9511ef48cbb7e1df1b1b0b6f2c002cb6f002cb6f0022c772df30f50b6f63f8c084fd3fd3f1b1b424220483df22403b3b1e21a2df0e24028cbb21b1b0608683df00ef2df1e026e0001ff5012df08c001b1b7d060671f6055883df4550605b8cbb351df41b1b0e422243df2e4cb524ef0001ff50e4fb0001ff6b48cbb6e1df1b1b4552252203df42d70df24242275f0e2583df54b0f112df88f28c2d70dfbb42251df1c4220c0001ffcb551b1b524252103df5e2412df57f217f28cbb3341ef3341ef63e9dfc2f5fd8dfc2f65223fc2f56c18dfc2f65b8cbb1b1b7d2c62c671f6140df140df083df2952df2cc1f6c1fc1f5b8cc1fab3df 53))) (by decide +kernel)
def ZfJ : List Zh := Zk Zd 512 9 (unB 62 0x2101818040507012200606010141c04b301818040507012000607010141c04830301c0405070120c0c23010141c04830305c040507012000606010152204830301c0405488120c0c0202838d804800181804056d012200606010141c0983080080a16020260c400202838080983080080a0e02026 15)
def Zor : List Nat := [906,1821,67,2982,3571,3994248,3364,3543,4029,1113,552,4015,3381,16244248,3993988,911]
set_option maxHeartbeats 0 in
lemma Zos : Zc Ze ZfJ := capStepP Zor (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 368 (unW 0xdbf0053ff2f03f9df53f81f1e0e3ff2f070f0e0e93dff2f070f0dbf2f270f7c3bbc0c200001ffdbfbd1df00c9b2ece3f2f2f070f00ce3f0e45f09bb93dfdb77270711ef3b73b7dbfad1df09b52aa3df52f2f070f00e5055db7023bbcdbf9d1df09ffb0a4fe4f071f0a10df0a10df2002c05020e0db0ec9b0e29cf003b20bc2dbf0c2f00fb0085f20071f1e02c1e0db200e23bbcdbf08f2ffb5fb00eb0e080f80f2e0db1d1dd1f001d1d3b1ddbf032ff2ffb5fb00f2f2e080f80f4e0db00703bbc5af5af001f01fe0db0722e03b00bc05af5afc2f00fb01f0b60001ff20071f01f0e02c001f00db201f0e23bbcdbf065f5fb71f030f0e0db0019f050e067f3bbc05f2dbf00993df01fe0db0722e03b00bc00c300001ffdbf8d1df05dd521d70fec93fdd45f45fbc5dddb77270711ef7b041ef0e07cc1fc1f3b86f00205df3b5c5c2611ef0dbf0fb5fb650df67f00809df0e0db81d1d01d1d5c93f3bbc5c5c00b041ef0500c1f693df0bc1d93f3b0bc5c5c2611ef0 47))) (by decide +kernel)
def ZfK : List Zh := Zk Zd 512 9 (unB 69 0x400c2006010142c04800610038080a16024000018182e0507012 3)
def Zot : List Nat := [3896,73,3381,4029,552,16244248,4079,906,911,2982,3993988,67,1561,357,3364,3998]
set_option maxHeartbeats 0 in
lemma Zou : Zc Ze ZfK := capStepP Zot (by decide +kernel) Zq (Zj 154 801 0 (Zb Zg 66 (unW 0xe51dfb041ef89b8e8f7c1f5c86fdfe9fb041ef084f0b0f2611ef0080fa10df0e07c6b3dfe1f025cdbfcd1df019f2f2f53d02050550df0080f550df050e0a93dfd611ef00720272020bc2 10))) (by decide +kernel)
set_option maxRecDepth 16384 in
def Zvt : List Zh := (((((ZhD ++ (ZhE ++ ZhF)) ++ (ZhG ++ (ZhH ++ ZhI))) ++ ((ZhJ ++ (ZhK ++ ZhL)) ++ (ZhM ++ (ZeZ ++ Zfa)))) ++ (((Zfb ++ (Zfc ++ Zfd)) ++ (Zfe ++ (Zff ++ Zfg))) ++ ((Zfh ++ (Zfi ++ Zfj)) ++ (Zfk ++ (Zfl ++ Zfm))))) ++ ((((Zfn ++ (Zfo ++ Zfp)) ++ (Zfq ++ (Zfr ++ Zfs))) ++ ((Zft ++ (Zfu ++ Zfv)) ++ (Zfw ++ (Zfx ++ Zfy)))) ++ (((Zfz ++ (ZfA ++ ZfB)) ++ (ZfC ++ (ZfD ++ ZfE))) ++ ((ZfF ++ (ZfG ++ ZfH)) ++ (ZfI ++ (ZfJ ++ ZfK))))))
set_option maxRecDepth 16384 in
lemma Zad : Zc Ze Zvt := (Za (Za (Za (Za (Za ZqB (Za ZqD ZqF)) (Za ZqH (Za ZqJ ZqL))) (Za (Za ZqN (Za ZqP ZqR)) (Za ZqT (Za ZmY Zna)))) (Za (Za (Za Znc (Za Zne Zng)) (Za Zni (Za Znk Znm))) (Za (Za Zno (Za Znq Zns)) (Za Znu (Za Znw Zny))))) (Za (Za (Za (Za ZnA (Za ZnC ZnE)) (Za ZnG (Za ZnI ZnK))) (Za (Za ZnM (Za ZnO ZnQ)) (Za ZnS (Za ZnU ZnW)))) (Za (Za (Za ZnY (Za Zoa Zoc)) (Za Zoe (Za Zog Zoi))) (Za (Za Zok (Za Zom Zoo)) (Za Zoq (Za Zos Zou))))))
def ZfL : List Zh := Zk Zd 512 10 (unB 69 0x1ac80c020281002148c0c070101408010a4606118080a04008523030ac0405020042918187c020281002148c0c021481408010a4606010940a04008523030080a160200429000c0c020281002dc8006060101408016dc003030080a0400d1e0018180405020043e981804050b010021f600606010140801052003030080a0400829 15)
def Zov : List Nat := [926,906,3478,73,16244248,3381,3376,552,522,3993988,521,2982,3559,4091,4063,3364]
set_option maxHeartbeats 0 in
lemma Zow : Zc Ze ZfL := capStepP Zov (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 687 (unW 0x83f83f0224d4d004d4d94f7b33801dfd6fd6f02d6f211ff5f0e373f03703df1e3601e383f83f46f26f0ac4d209f25b0b4f27b2867f2d6f2b8f0e211ff5fcd6f0df0373f20ec940001ff220d022e9f22323823df6200283f83f1ac5f0dfac0231f5b17b0e1879dfdaf02c7adf031be6df105c2df10164100183f83f06c005b4d37b35bf201dfd6f011f11f2111ff5fc4ff4f38edf33b66dfbe6df03fa2df303601e383f83f5b6c025b6c6c237b0e3101dfd6f111f11f2111f11f2f5f1e373f431a2df303e383f83fac89f570001ff04d94f094f0ac05bf7b0e4facd6f31f11f301df010f5fcd31fc4fc4f0373f005311ef2bf5311ef6c008b06c00a2df06c3030083f83f26cf005b007b0ef0dfd6f11f879df879df20f5ff4ff4f0373f00982df200602060230300960001ff083f83f4d300f0df0e0a0f0a0f7b3171e033030300e3dd303a42df01e383f83f6c25b6c4d6c24e3812d6f22111f2f5f33cd5e34c4c52f3300e38b61e37b0e383f83f025b04d004e3ee0df12d6f02111f0f5f8e34c4c52f3380e38b61e37b0e383f83f1e04d004e321f12d6f0e011f0f5f7e373f052f33e13df0e394f094f0e37b0e3072f804d0e0710df0710df0e021fe3f52f9b1b7df052f26fc6fe3f52f05a4df052f710df6af04c8ea31ef04c04c0e731ef04c0e731ef04c4c52f073fe731ef9a31ef09f72f0e0a0f0e0f531ef086f0cba31ef2e04d8e0ec4e0a0f0a0f2e021f152f27f1b7df052f0c6f052f05a4df052f06af04c0e04c04c0e731ef04c0e731ef073fe731ef9a31ef2e0a0f0e0f531ef2e066f10cec0c9b98070001ff19f18449b4d4ec2b2b0cb0f7e2b62f2731ef89b21f19be9fc6f121f421f0e2b6a0001ff1f50001ff19169f1412b2b4c4c21f12731ef1dd966f2bf1410e2b1d0df1381df11d7f0c070001ffd4fd60001ff4db9f86f5e2b21f2b62f4831ef1831ef560001ff21fe8f9be60001ffc6fd7f21fd50001ff21f0e2b6a0001fff50001ffacfa60001ffd4f18f2b2b4c4c21f27f4831ef850001ff1831ef97f66f0cf860001ffc9f070001ff0e2b4831efda0df281df05f9b 96))) (by decide +kernel)
def ZfM : List Zh := Zk Zd 512 10 (unB 72 0x3030080a041b8460003030080a0400d260003030080a0400d220003030080a16020520008018180405008520003030080a16008520003030f80a04008528403030080a04008524203030080a04008521003030080a04008523003030080a04008526203030080a04008520620030080a04008520653030080a04008520610030080a0400852 15)
def Zox : List Nat := [906,3543,926,2852,14113808,3571,522,521,3559,552,1113,3381,7925888,1302,3993988,4093]
set_option maxHeartbeats 0 in
lemma Zoy : Zc Ze ZfM := capStepP Zox (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 636 (unW 0x50f0e031f0e050f05e31511df050f031f0033c1e33921ef03e3033c4fc4fd331ef3398f00e3b66dfb66df70f334c338b1e33e04e315050f031f0033c6e34c3394f094f0e370f7b70f0e3d12df0e30e0a3f1e03e3a3f312050f031f0033c2e3a3f1e34c33d331ef023dfd331ef0e370f7b70f0e3912df0e3e731efe731ef0240e03210df3210df030017f050f0e033c0b0fdf173f20b7df073f73f50f2be6dfbe6df31f173f04a4df373f73f3c26af74c3004c34c4c74034c3732731ef2731ef1809f17f8b0f118fc721ef27f470001ff85f81070001ff11f00dff00df1f00dff00df1f00df011b0f62f186f169f0e1e8f62f760001ff62f18cfe9f127f2bf21f11f00df19a31ef9a31ef3e04e31e050f0e033c3b0fdf373f30b7df373f3be6df373f34a4df373f3352f3352f0e352f3352f36c25bac6c6c50f23e3a9f3011df12250f231f1233c6e373f733923df0e364e346f860001ff00a3fa3f07cf94f7b0e6f00219fe6f50f31f3c03e6f50f73f2e03039e6f6ce6f050f050f606c0e05d5d053f5b27cf89f805b7b560001ff5b610df99f610df610df12c721effe0001ff99f50f56f3c035b3d331ef5b73f40645b35b3d331ef9d331ef5b05b645b005b720001ff10e3f1221099f7b2f0df1e162f72150f750f31f131f713c13c03fdb0fdf119fd1fd4b1b23df4112b100cd031f31f0d331ef7b3cd30e02d01dfcd50f31f3c06f33c4fc4f3b0fdf039cd3cd03a23df01e30225b0d331ef7b0e3f00dfc7f12c01df250f31f3c0e373f71e3e9f3923df1a2df1e30ac17fac94f5b6cf007b660001ff0e0bb8dfb01df011f11f25c5b3c030394f073f00e3f6c0e030394f094f0606c1e02007b3c3c001a8f02879df879df31fd6fd6f3c030b7df0048f2006021e0b0fd60001ff0094f7b33901df025c31f3cf4f98f33f4ff4f0b7df03113df300e3601e3 85))) (by decide +kernel)
def ZfN : List Zh := Zk Zd 512 10 (unB 71 0x1818040502034023783030080a04048046f0003030080a04009a20c0c07010140801344000c0c02028100276800181804050b010230003100180a040084600060615814080108c400c0c02028100211a701818040502004230606038080a04008460c0c02028d0080108c1818040502034021183030080a0404804230003030080a0409046 15)
def Zoz : List Nat := [906,926,902,2,3571,14113808,552,4093,4063,3993988,3381,3364,911,2852,4079,7925888]
set_option maxHeartbeats 0 in
lemma ZoA : Zc Ze ZfN := capStepP Zoz (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 702 (unW 0xe6fac4db4f2a3f62f52d6f9df5f3cb7f0b7f256f5b56f032c4fc4fcd98f29bfa3f150001ff54f52f54f6af6af03fc7df5fc7df24d13f4d0e21b7df21b7df20203232ac4d4d00a3f5a8f009df5f3c52441df02030c4f98f00a3f054f52f54f0e03024d04d3e020e0323e6f025bac04d00b4f3e3a3f3fd12021033c3c4fc4fcd33f4ff4f0e3a3f1e354f3354f38b61e37b0e3e22df0e346f50ac4d2825b0b4f232a3f1e23cc4fc4fcdf4ff4fdd8a0001ff20a3f411df54f54fc23df62000e2085bac08b005e318072f1033c4e338edf63e3931df33123df0e300e38b61e37b0e3d10df37b3e731efe731ef0e0ac1e03030030e084e033c03c0173f32f073f0073f0373f73f3c06af0300370f303073f073f30ac3e057f3e085fb0f0e0b0f003c00911dfbe0943df04d04d0e0bb8dfbb8df70f04d0122df04d07e31ef7e31ef0e0ac1e03e3a9fa9f331021df1e033c338edf36bf33921ef36bf36bf0e36bf338edf3233df3a3f34d3a3f35bf5bf70f3a3f3022df3a3f30a0df1081826f1010fde3f353f2e162f53f1e11df21f3c13c0313fd1fd16bf41e1723df113139fd1fd4b170f2b70f1121f121f4e02e3153ff11df3c5e36bf03300e30370f370f3f12df346f00ac008bb0f00b4f030066f819b3ccdb0f0e03411df36bf1e0ec840001ff000d0e0cb0001ffcc2df030370f070f0e12df0ac0331ec1e033c33c221df003c33c336bf033003303f12df30370f370f1e3e6facddb4fa20dfa20df62f32f1d6f9df5f3c0ec56f5b56f03a20dfcd9b570001ff6bf13f070001ffa20df73f852f0f21df039b1f1dff11df55c270f270fa20dfccfdd1df221df20c0001ffcd1dfa4f323ddac0c1e018fa8f009df5f3cfbfdd8b0e3f030611df006bf0e073f052f0e03070001ff00d0e070f070f08bf100001ff00812df891df0303e6f00c5bac09b00b4f5e3fd180460001ff1033c1e338edf63e3b40001ff33b6edf761df0e3f4f3370f354f3354f38b1e3 90))) (by decide +kernel)
def ZfO : List Zh := Zk Zd 512 10 (unB 71 0x1818042902810021283030084a0502004250606010142c040084a0c0c02028b808010941818040502034021283030080a04048042506060101408510084a000003030080a042fc000c0c0202810025f8001818040502006950003080080a04008de8406060101408011bc400c0c02028100237830301c0405020046f0606118080a04008de 15)
def ZoB : List Nat := [906,3364,1113,4093,3571,3994248,552,2,2982,521,4079,3478,911,7925888,16244248,4063]
set_option maxHeartbeats 0 in
lemma ZoC : Zc Ze ZfO := capStepP ZoB (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 666 (unW 0xaa9c9cac89f50a3f00ac05bf3c3c30ac31f103c06f00f4f31f031f361df003008b06c08b06c3030086caa5a3f6cf007cf5b7cf00a3f6921ef6921ef30b7fa3f103c06f00f4ff4f43fa3f0f4ff4f0343f043f0606c0606c30300732df2aaad0df09c3050e0a0f0a0f33c33c2e52f3cdeedf0303373f3303b42df01e3152f352faa500001ff19c315051033c33c5521f3c33c06f161df3f4f1e3e4f3e32df44e3aae6f9cacb4f562f51d6f9df5f3c055b03506f5ab0001fff4f730001ff52f061df5035c2e4f13f55253afed1df52120df55323aa518f55a8f019df5f3c5527f5b503506f50f4ff4f7b0001ff730001ff52f620001ff5030d05209f650058bfb91df52822df55323aa9ca0fa3f05bf21fd6fdaf01f5f3c99fb51df99f0e03006f00f4fa0f0a0f52f03008b06c0e021f421f2412df06c303aa09c0d60e03480df3480df0308800d6033c480dfc4f03f4f03000f0e303aa09c2e04e31a4f1e033c300e300e304e300e300e300e300e37b0e300e3aa09c2e04e3121e033c3c4f3302e3b66df3303300e300e300e37b0e3037b39c31ef9c31ef09c0e09c004e31e4f9c1e033c33801ef398f398f33801ef3b6adf398f35011ef398f2e343f4e3aa09b5b09c89f009c09c37bf5b0e0129ca0f3c035b3c4f98f4e035b305b63e05b1a0df1aa09b129c9c2109c32d0001ff1e162f529c521f3c13c03c4f98f4b0e101031391412b11920001ff11aa46f00ac9c0541df200b4f9c03029c0e23cc4fc4fcd98f2e031e020e03232e02aa9c1ac5ac9c09c031f6cf09c03a9fa9f009d9c9ddaf009d9d3cc4f98f0e0313009d010e031363e09d19d 75))) (by decide +kernel)
def ZfP : List Zh := Zk Zd 512 10 (unB 72 0x180181804050204a0003030d80a040084a0018030080a040084a8403030080a040084a4203030080a040084a1003030080a040084a3003030080a040084a0620030080a040084a0653030080a040084a0610030080a040084a06ac030080a040084a0606038080a040084a0606118080a040084a0606158080a040084a06061b0080a040084a 15)
def ZoD : List Nat := [906,1562,3571,4079,3994248,73,3573,521,2982,552,3364,3478,1821,7925888,16244248,2]
set_option maxHeartbeats 0 in
lemma ZoE : Zc Ze ZfP := capStepP ZoD (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 649 (unW 0xaa09c0ec7df09c9c06f5031f31fb0f0b6edf906f04d00302c4df306f93540df0304c057fdeedf906f50572f033c540df00f0c4f3c4fc4fb0fec00f3c4f3540df36af57fc4f3aa6c9c55b6c4d6c6c3e3a9f3151516c33c306f861df6e34c3364e380e3bc31efbc31ef09c0031f04d004e33e033c3ec7df306f3b6edf306f32c4df306f3deedf306f3fc7df3cd3d331efd331ef33cd33c4df3cd35311ef3cd3aa46f50e07cf4d30e6f005e6f3c03ec7df0e04c00606c0e0d32df6caa0b0f5b5b7cf9c89f505b3ec5b640df99f640df640df1351df99fa0f3c035b3b6edf905b5b4c05b645b005b45b2a0df1aa09b159c9c9b1099f4d3551df1e162f515c6f3c13c4c4c03deedf9114c14b1033df4112b11d10001ff11aa09c9c009c9c0031f31f0e04d2e3081151df3c0300e30303f23df01e3c32df3aa0ac5ac9c5b4d6cf003b0f0e0bb8df4d09b5b0001ff5b4d3c06f0e03039c4d140001ff004c0e030309c09c606c4d04d0046caa059c004db7f33c3c00a8f013c06f0e039c04c0e030309c09c6010e012aa0532f004d43f0e309bd41df3cec7df0398f0e3f4f000e3601e383aa0554d4d004d43f0e30553c06f02e34c0e3601e3a32df3aa46f50ac4d4d9c5e3f55b0b4f9c5350c9c5153c06f5018f9cec0001ff503811df4c0d059c29c0d0d5323e23df65005932df2aa9c1ac5ac05b31f5b13a9fa9f11c6f9ddaf01c7adf3c06f800313114c4cc6f01611313641001c6f1c6f1aa9c06c005b4d33a9fa9f35bf06c13cb6edf036bf334c03601e343aa9c5b6c06c5b0e6c33a9fa9f0e316c16c3c06f461df6e34c03e343 74))) (by decide +kernel)
def ZfQ : List Zh := Zk Zd 512 10 (unB 72 0x606010141c04048060003030080a04150060606038080a04150060003030080a045400600030308c0a04288061003030080a0428806a003030080a04288060606038080a04288060003030080a04a60060003030080a046e8060003030080a0400d2e0000018180405020760003030080a04008761003030080a04008ca0003030080a04008ca 15)
def ZoF : List Nat := [906,781,2852,926,3376,16244248,3478,2,7925888,1113,3573,3559,552,3381,4063,4091]
set_option maxHeartbeats 0 in
lemma ZoG : Zc Ze ZfQ := capStepP ZoF (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 710 (unW 0xaa9e0df050f950001ff050f50f0050d0050f050f1e0710001ffa8f009d9d31ff5f52f52f02dd7c22df071e05c43df0050f050f1e052f052f2720aa50f50fe6f5c226fac55c50f2b4f252950df22950df62fe3f772d6f250f29d9d31f72f5f228b677027b272cddd5e3f5c22f0001ffa11df254f950df4c4c52f72353df70732aa46f52ac2b0f226f2b4f0e20c52d6f2591df229d9d31ff5f333df62002cd0ce81df254f4c4c52f253df202aa0241e0c20df0c20df0e0b81df42d6f050f2daf6740f5f02323df4720050f750f28b676c007b07206c2e054f04c4c0024c4c007b2aa021ac8b050f20d40df0d40df00148edf1daf2079df0dafdaf50f2466df0daf256f431f06031f031f070010e01054f04c4cb511ef0daf24c4c512df031f05a0df4aa09b422400881df1e462f7250f750f48edf41447472b406c54f4c74c4c412d0df4aa09b43e0781df40e042250fdaf046e099f54f0e4c00aa46f00ac08b200b4f0e01e2daf02b0f1d2df0e0681df00213df23e0cd0e054f0e4c00aaae072050f09d9d31f1e094f094f0e07b0e0cd4e054f04c006af6af0030aa0681dfae072050f09d9d31f1e0250001ff0e07b3e050f1e054f04c00053df0e030aa3e04e315050f09d9d31f003303303e354f34c3300e300e300e37b0e300e3aa672f631f8b8b663c80df3c80dfc80df3c80df8be3f8650f26f9d9d31f68b3c80dfec3638b63354f34cec3aa085b31f08b005e318050f09f9d9d31f1033ec0e360e36bf65e3c71df0e3520df0e300e38b61e37b0e3042df0e33a0df1aa18189b16c381e162f9b150f69f50fc6fc6f31f1571df119f4f154f11914b1133df4112b11f00df11aa6cec5b0e6c4e319b150f69f9d9d31f16c33833f4f3e354f3371df33110df0e300e38b61e37b0e3020df37b3 82))) (by decide +kernel)
def ZfR : List Zh := Zk Zd 512 10 (unB 71 0xc4002028101201800194c040502024030003080080a040480684060601014080900c400c0c02028101201b301818040502024033003030080a040480600060701014080900c18180e02028101201830308c0405020240306060b8080a04048060c0c2b01014080900c1818042902810120183030084a0502024030606010142c0404806 15)
def ZoH : List Nat := [906,2991,3571,3994248,902,552,3543,2,3364,1561,1113,16244248,327,7925888,3381,3376]
set_option maxHeartbeats 0 in
lemma ZoI : Zc Ze ZfR := capStepP ZoH (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 784 (unW 0xaa0ac8cfac0d75f400460df0840001ff0d460df0ba8df00e8f45c9d9d0d049d9d75f400494fae0001ff9c5c9c9c75f4009c0460df5c01b0001ff0d00d00d11df1e05cd031efd43df94f09c5caa0b0f2a0f400d0a3f00e50df03c3ce50df0e04801ef1a8f2869df1a8f0468df0a8f2b7f79c29c9c74b7f09c072010d054f2e01a7df0a8f25011ef743f09c2aa0d50001ff0da0f600d0e0130df0130df0e00a0001ff85c0d00d9d6005c43ffaf650001ff5c94f94ffe0001ff643f043f0130df5c0d41df1e09b05c5011efc43df43f035caa0e3f627cf32f89f5075f64a0f0e40001ff6660df99f660dfa0f660df9d9d6299f1c0001ff99fa8f049d9d56fa0f64676299f999f2cf646a0f0a0f0660df0ec6671dfd331ef66a0f27fb43df05b0c7a0dfaa00cec2ec17f260a0fa0f99f400c650001ff0ea2f7724801ef4b19c1df745f79772733df4772b70630001fffd2bf3c1df7953df7ef0001ff1aa0ec5218f52a0fa0f60a0fa0f99f8b1df00e5a2f57252a8f4b79d772df0001ff9b2df779705fd3b1df853df7ef0001ff7aa053f00cd750001ffcd00a0fa0fd331ef0e0cd0020c0001ffcda8f009d0e07029cd091dfcd533df0fbf03006f53e03aaa0fa60001ffac59bd4f75f950001ff2b4f252760df22760df8fafecd50001ff24801efb9ffbf229d4a1df0e2cfedfed2dfaa1df59c222f8c2df9cf29c29c9c2cf3aff50001ff29c2760df2cd570001ff585fb0f21a1dfb11df2760dfc91df285fa43df922dfc50001ff9c2aa46f0d0a0fac0d2470001ff260b4f220226f52a8f02fc1df0e29d220001ff52222f22722e9f62002cd0d202653df202aab50001ff6ac5ac0d01256f75f64f40df0f40dff40df9c1df9d869df01daf0209d6c2df764600760631df609d553df701aab50001ff6ac5ac0d0426575f642850df0850df2850df7c1dfa8f049d9d629d9d629b2df77020760d4f6c11df453df705baab50001ff0ac5ac0d0e060a3f0e05bf6c1dfa8f0e029d9d60b2df440001ff0e070260603006bf2e03aaac5ac89f5000d0e0ac03c3c005aca8f009d8af03a1df05ac5ac8b0508b2df052e0ac4e0aa2a0f7a7df007cf67cf00a3f6921ef6921ef005a8f009da3f60205260206023e0a3f3e0aabd0df0950001ffa0f0e050d1e0a0f0a0f003c1df1a7df0e052f72f7c42df070304ce43df1e073f21e03 107))) (by decide +kernel)
def ZfS : List Zh := Zk Zd 512 10 (unB 67 0x194c0c02028101a01ba681804050203403610030080a0406806c0c0701014080d00d8184602028101a01b0325804050203403606158080a0406806c0c0214814080d00d8180425028101a01b030080a160203403606010149e04068060060601014089200c00c0c0202810760180400c0c0202824030030305c0a0404806 15)
def ZoJ : List Nat := [906,3901,73,16244248,4079,292,2982,3571,67,3364,7925888,2991,1592,1822,521,3993988]
set_option maxHeartbeats 0 in
lemma ZoK : Zc Ze ZfS := capStepP ZoJ (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 726 (unW 0x5c29c5c24db7f23c3c2262fe8f2a8f220ed6f3c09c29c4002cd5c29c00f1b7df025c225c24db7f0e262f51e23c7225b002cd5c2b7f00f025c586f5ce9f4d43f2930df930df62f4f0001ff5c5c11f11f25c3c005c75c203d0001ff5c5c5b035ccdf4f98f2f31df00ff4f5c05c0346f52f6f4d4d9c29cf213f2ac9c0e272f529c23af0e23c0d029c29c0d227226002cd26f9cd60001ff200f029c13f55c231f5c050df2a9fa9f050df050dfc721ef302df19ddaf729d9d3c07431f031f07cd13f00f00f731df13f00f57f019c13f55c255ce60df2a9fa9fe60dfe60df62f202df47223c5b0e7247cd13f00f00f531df13f00f5b0001ff5b9c13f55c213f4dd20df2a9fa9fd20df5bf62f4f0001ff413f11f11f213f3c0ce0001ff0013f76c26413f03d20dfcd6bf13f021df03e6f9c89f513f4d5c2ac55bf3c3c2562f5460001ff31fd4f5823c058b6508b8b500205cd00f00f31f8506c26cf213f5226921ef6921ef2262f52b7f223cb7f0b7f25b062200202cd43f00f8e1df2028cd0df9c4de10dfcdd4fcd55c213fa0fe9fa0f23ce10df3c8811b7dfbf1df5a4df3c074037cd4c5c031dfe10df73f2704c4c39c4dc60dfcd840dfcd55c213f31f160001ff31f2c60df62f440001ff73c72071af007cd55cf21dfc60df272709c2a0f404d0e0680df0680df05bf00fd9d1dffd42002daf6740f5f03c2fd523dffd47200728b674007b03c73c2cd0051df0e000f00fa0f1e011f2003200c2604d0e0830df0830df0e0fd8d1dffd711f20011f29d611f0f5f011f11f3c2fd423dffd77200728b676007b072cd0f41df0e000f0e073f70011f2910df7007b20c9a0df04b85fd4b89b09f59d66f9cf99f72ffd54d4d37f4b5f5f45feafa2ffd45fa2f54ba2f545fa2f21f21ffd562f040001ff77c6fc6f27f69f21f721f45fa2f76e0001ff11fb10001ff5311efe4ffd566f4b56c1df00fe11df45fa2f3111eff43df21f1c1dfee0df76460001ff2654d4d75f62252850df22a9f850dffd6d1dffd72a8f6729d62f5f23c2fd633dffd772230df272cd0c5cb1df62600f431df2850df711f2b53df7c22df772 97))) (by decide +kernel)
def ZfT : List Zh := Zk Zd 512 10 (unB 72 0x3030080a71020060003030080a34020060003030080ade020060003030080a97020060003030080a04498060003030080a04380063003030080a042c8060003030080a042c8060008018180405068060008030080a04068068403030080a04068064203030080a04068061003030080a04068063003030080a04068060620030080a0406806 15)
def ZoL : List Nat := [906,2991,4079,2852,3571,14113808,2,97,3364,3381,7925888,1113,4063,2982,1367,521]
set_option maxHeartbeats 0 in
lemma ZoM : Zc Ze ZfT := capStepP ZoL (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 730 (unW 0xaa3731ef3731ef0ecce0e4f2e07b0e021f05f20e09d0e03c0e0700ac098f6e0910df0e030e0aa09c72f431f0122df003d10df3d10df03d10df0723df18ec008d9f61007b33cd10df3c1c6f1ccfe8fc6f08bf79fc6f100c6f33cd10df3c104c4cac303022df033d10df30033c6f033aade0df009cbe0acddac6e07b03c03c021f4700c6fc6f512df0e03c0e07004c4cac8e070aa09cce0623df4e07b0e021f4940001ff00c6fc6f9b0e03c0c6fc6fd10df1e04c4cac8e030e0aa00c261e050990df0e09b720029d60f5f03c2c50df772007266007b0720ac53e052f020032aa69c248b422e80df2e80df224840e264223c2c40df472027264027b23c73c2e02dfac570001ff6248b2e80df420432aa09c9c09c031f31f4e09d6f9df5f3c9840df1e03006fe51df1e03aa09c20c1e0940df0940df0e0d02df72d6f029d70f5f03c2110df772007267007b0720ac251df5e02007b22731ef2731efaa98562f99c9c53f59d969fc721ef962f5a4f598e0001ff962f9f60df99f60df59f60df21f5410001ff7c6f202df21f721f9f60df79d61dfb0f962f5e3f5002df321df9f60df21f9f1df3c0001ff71831efca0dfaae6f1e7f2f6f1442b4f2560001ff12f60df22462f272c721ef162f262f286edf73c22724fd22721ac15c2412166f162f27fd2aa46f525ca3fa3f57cfe6f253d8dfe6f55c262f95c9d3c05c5b005c5c5fc7dfe6f06c5d5daa5ce7f13f27cf9c9cf6f89f513f13f22d0001ff13f470df4f6f470df470df9d9d13f2c721ef949d3c0d4f400470df13fec13f200001ff5f1dff6f13f05b0cba0dfaa5c0ce3f25c9c9c213f9b453f20c950001fff60df2f60dff60df53f737f793c73c4b7472b72f1dfc61df97f1640001ff70d0001ff1aa5c9c9c2fc7df9c13f31f31f2bfec2840df3c4df840df860001ff219f94e0001ff9d3c0fb0001ffb6f03840df06f5151df840df03aaf6f5cf6f5e6f9cf6f13ff6f6cf213fb4f2650001ff5c270df270dfbb8df62f902df45c25c9d9d5c3c005c75c209c5c9c645c005cac5c85c9a0001ff9c121df06c 95))) (by decide +kernel)
def ZfU : List Zh := Zk Zd 512 10 (unB 71 0x18180e02398140801800000c0c020a81003000801818040b0200600000303008160400c00000606010640801a10181804050b010031003030080a16020060c0c07010142c0400c181846020285808018001818040517010030003030080a4f0200600060601014700400c181804050b0e0080180018180405a7010030003030080a0e02006 15)
def ZoN : List Nat := [906,926,73,2991,552,3376,4093,3994248,2982,3364,4063,67,1561,4079,7925888,11983360]
set_option maxHeartbeats 0 in
lemma ZoO : Zc Ze ZfU := capStepP ZoN (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 705 (unW 0xaa46f00ac4d0182df20b4f0e06921ef6921ef002e20cd000f00f0000fb921efb921ef006b11fb631ef5d0df66a0001ff6ac8b4d66b80dfb80df68750001ff68bd72df3c0001ff60a1df68ba72df581dfc72dfb9f67bf600f8b6b972df311df242df11f4c0001ff0c950001fff931ef7d0dfe7f10cec0c9b9818fd7f1844fd9b4d4a4f0e2b19b3d0001ff1462f3af8e8f18aff91df121f40e2b272df1e61df19fd1d62df1400f16b0e18bf1f931ef6d0df16f18fb8facf60001ff4dd7fe60001ff2b2be8f9bc60001ffb9ffe0001ff2b0e1dfe62dfe91df362df881df2b2b172df551dfc62df041df262df00f821df6bc52df211df142df11f8cfb631ef8d0df00d8b6ac04d08b0072f0580df0bb8df00af0001ff2c0001ff0c9f0d8b6000b0001ff0da0001ff0e000f00f4cf06b0e011f85faa4e0df0053f4089f0e03ec43e0e7f400332df0e0a0f0a0f0014a0f0c71df434c0e06b073f40b40001ff1aa3e0df10818ec10fd4d385f1e1010020df0e19be7f119a0001ff1a0f4a0f2b189b0001ff10d0001ff21f10371df134c4cfdd53df16b1b0fdf11aa1e0df046f00ac4d088a0001ff00b4f030cd0cd50ec2e0e9f200a0f0a0f00442dfc91df17cd4cc53df2e0306b073f20aa0e0df01acd7fac0031f31fac0030e0d9f2e0d10df100d4f1e0bf1df0b511ef0e04c001d0001ff13006b0be6df10aa87e0dfb0f84ac84d405f3020df3020df020df342b1120dfa4f0189a0001ff61047b3020df113af3af18bfb91df121f43020df18303f34231df36b330133133aa0e0ac04d8e0120df4e031f031f0d0f7bd0f0e0632df75e011f11f700061df4e06b1e011f711f0aae6f0537fac04d00b4f050120df2e02bf5672f00d0f7bd0f0120df59b9b505800120df020dff22df750050e01c0001ff06b1e035011f37faae40001ff0e6fac4db4f4e0a0f0a0f3e0d0f3d0f011704c006b004c4c373f111df0aa0e0ac04d003030030e0d22df6e07b30011b7df21e01b7df031b7df0054f30030036b354f30054f54f33054f54f33aaae0df009b00ac04d8e0e4f6e00111ef7b0111ef0e0b22df75e011f11f70e0f51df6e01111ef06b2e011f711f0 99))) (by decide +kernel)
def Zdd : List Zh := Zk Zd 512 10 (unB 69 0xc0c80010140801800606011fc0a0400d0030300872050200600181804390281003000c0c022c0140801804203030a40a0400d0030300852050200630301c042902810031818a8021481408018006060153c0a0400c00303008b8050200680181804250281003000c0e021281408018c0c07010940a0400c00303008e60502006 15)
def Zjq : List Nat := [3901,906,4093,3364,292,14113808,2,3376,521,902,3993988,73,4063,926,4091,7925888]
set_option maxHeartbeats 0 in
lemma Zjr : Zc Ze Zdd := capStepP Zjq (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 668 (unW 0x80e0dd0a0f004d4d0e04d4d2e0ac1e07b2e0e3f2b7f1e079e033e04c0e00c06006cf094f0060e094f094f1e0ac3e07b0e0f92df5b7f1e064e043f0e000f0e030e04c005b0df4084826fd4f144fd4d4fdaaffd40cf02e0001ff1e45bf2b462fab0001ff45c1df121f121f21f4406cfd43f00f00f1414c001df00a92df004d00c40df5e0ac1e05bf007b0e047e1df00b0f00150df4e043f0e000f00f1e030e04c1e082e0520df0e094f094f1e0ac4e07b0e0492df6e1df2e01c2df3e0261df043f0c4f0e000f0e000f00f31e06af005d5d4d08b6e89df089f5d411ef694f0a0f008b8b286df089f90a80df0a0f0a80df068b407df989f50556f292dfa0f00a80df08b8bd311ef089f543f00d23df0a0f0e04c01c0001ff0c4b0df00c9b5fd85f60407df944d94f4b94ffaf00cbf0001ffaaffdaafaaf2baaf62f55e1df521f121f21f7aaf06c5311effd43f00faa2df14cff0df46f0089f504d08b5000d0e08b0d1e0ac2e072f5050001ff5eaf0cd0e000f004ce6ffdaaffd8b0089f86f04d0094f094f0ac2e0fd53e0cd43f0000f004c0e0a0f2e065e0ac1e05bf007b0e0420060064e043f0e000f00fa0f0e030e04c0e00c0a0f006cf094f0060e094f094f1e0ac4e07b0e0c82df4e1dfb7f0e0a0f063e0f4f043f2e000f0e000f00f300f4f1e00c2b0df00c9b28825b0a0ffd6cf4b4615b0b0f09fd0cffd00c730001ff0e970df2b970df62f52b7f521f121f21f7970df06cfd43f00f7a2df14cef0dfa0fa0ff6f60d411efb20001ff660689dfb8f6608b5c0001ff6200ac50380df20e0380df08582df2b7f22602681df002cd0543f02000f06a0001ff1e04c0246f00a0fa0ff6f6cf0062006600621e0ac3e0201e20cd1e000f004ce6f00a0fa0ff6f004d0e0ac3e07b0e0fd940001ff21e07b2df2e0cd0043f0e000f0e030e04c00 84))) (by decide +kernel)
def Zde : List Zh := Zk Zd 512 10 (unB 70 0x60f0301c04050200618f40c0701014080186240301c040502006400c0c23010140801b0030308c04050200618180e23010140801800303150040502006000c0c47010140801800303540040502006000c0c810101408019003030ac04050200618180e2b010140801800303188040502006000c0c74010140801800303174040502006 15)
def Zjs : List Nat := [906,3901,4093,3376,926,902,3994248,32,2,4063,521,73,3364,7925888,16244248,3571]
set_option maxHeartbeats 0 in
lemma Zjt : Zc Ze Zde := capStepP Zjs (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 799 (unW 0xaaf6f6f6f0d46f6001c0001ff62f6f6f6f5632f269bf20b4f0900001ff64af4af04af24afec2df62d4f47c0001ff62cd09b6c9f605b600f00fd21df4c3731ef3731efaa41f41f2246fb9f20300001ff22a0fa0ff6f604d2543df242b4f03c3c3e24cf22591df2221f2cd02e40001ff840001ff200f4c2aacd0cd0d46f000d0e0a0fa0ff6f004d0a4fce0001ff00b4f2e0dc2df025a1dfc03df2d0001ffcd500c31df2000f008b0df1aa0818b0f611150df0e1805f113af14cf1056ffd400e0001ff1e12b11c721efab0001ff19c1df48edf41101fd43f100f00f1100f4c1aa00cd0e0ec0b6f9cdcb2dfcd0056f56f0056fcd0e0cd030e09d9d79d9dcd9ddaf009d06f561df043fc4f000f00f3000f06af9daa46f60f6f6f6f50ec20e61f60001ff2656f56ff6f1e640b4f450df0450df0450df450df2c2df0e9dce0001ff19d9d7daf029dcd601000f00f831df600f4c9da631efa631efaa0e3f2b18b86f0082b2df56f404d00610e0150df0150df07b0150df1001d4facf08af3a1df10e0150df10143f1e031000f0e04c0301df1aae6f65b7f0b7f69cf556f56f668b4d6656f56f6608bb4f556350df57b5350df568b8ec565150dfdd7568b5350dfcd8543f6508f0001ff35600f8b5350df4c342df5f0dfaa02619b20062a0f40600610e0180df0180df07b0180df2001879df206210e0879df20143f1e032000f0e04c0879df2aa0ec265be4f2a0f5b07a7df66008b665b0e050250df07b0250df2005b2df260262725b00205b61e032000f0e04c027b0df4aa084880109b46c4fd53ffd42c0001ff61404fd4d32e0001ff1e42b45bf62fab0001ff4bb0001ff1b81df44121f403fd43f6bf414c201dfaa46f00cd0cd5082e069f20f6f6f6f4d06600b4f030e05bfca2dfb9f4c81df026cd0036bf004caa1e08b043f043f0e0d23df004d8e07b2e0aa2df9e1df1e073e0361df043f0c4f4e06af00aae6f0543f043f057f6c89f8b6604d008b8b66c00b4f050e20df07b0e20df6c00fd260001ff505f90001ff9b76c600e20df006c43f1e036c08b0e04c06caa080e0dd043f043f0e0a0f004d4d94f8e07b2e07a2df8e1dfb7f1e073e0f4f043f4e0f4f1e0 100))) (by decide +kernel)
def Zdf : List Zh := Zk Zd 512 10 (unB 71 0xc480601014080180018bc0c0202810030000018d40405020060006061a8080a0400c0020060c010140801800000c18020281003100303030040502006000606060080a0400c000c0c82010140801802100c0e02028100300030801c040502006001006038080a0400d080c0c0701014080188018180e02028100330030301c040502006 15)
def Zju : List Nat := [906,3901,2852,4093,3376,3994248,2,926,521,1113,552,4063,7925888,16244248,3559,902]
set_option maxHeartbeats 0 in
lemma Zjv : Zc Ze Zdf := capStepP Zju (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 782 (unW 0xaa000d5e0ac6e07b5e0d03dfbcf00700cc0001ff3e0661df2e000f06b3e0aa000d000d0d6ac08b8b0001ff661e0b4f057b0240df50240df0e089cf566f903df7501b1df0d600240df00500350e000f06b004c0af0dfaa6840001ff6ac8b8b66f80df390df6390df390df6a3f8b303df8d0001ff650f791df68bf80df390df203df3af6e31dfa3f600f8b6bf80df390df4c742df9f0dfaa60a40001ff265b0d25bac06cf660608b665b0e0560390df07b0390df20a3f0103df260ce0001ff262725b00205b60341df0e032a3f000f06b004c020c0c0dfaa98e40001ff3e0001ff132f44fdf82df243df4c9febf10c6e0001ff22f1122f9122f22f1462fd4f8f90001ff150f0a0001ff50fea1df121f4122f19f2df1271df19fd10f2df1400f16b114c1701df1aa0b0001ffe40001ffce0001fface82dfcc0001ff3f0001ff282dfebf22febf22f22febf22f22fce1df3f2df50fda1df4c2dfa81dfebf22f7f2df951dffe2dfd31dfea2df00fb21df6bebf22f4c642dfbb0001ff0ceb0dfaa3b0001ff14b98b50001ff2941f41f27d0001ff27ffd4882df05f043df43af20c962df22f22f122f2b22f62f5210a0001ff5ea1df1a2f5721f22fce2df171dffd260001ff1013df100f6b4c601dfaa4b0001ff4bb50001ff2c50df50d209fac5fe0001ff4b782df28b5d0001ff669f0225ebf222f27b222f2222f22f24f2df2da1df2a60df272850001ff0e267f51f2df4b241df20cb0001ff32da2df00fa21df6b222f4c542df2aa2e00d00acae07b2e04e2df20ca1df0e079e030000f06b004c006d31ef6d31ef0e92df0689df646f0d411efe33df94f600790df0288df046f90790df50e0012df0dcfedf946f5dd2df50f5600790df0d00fb7df046f5050f5000f06b004c07f0dfaacd0dcd00d6ac00b82df0d411ef1e0001ff94f60b4f0040df0040df00040df040df008bd2dfb8f07d1df0dad2df53f5b0001ff600040dfcd098fd9f098f98f3a31df000f06b098f0c53df0db0001ff72fcb0dfaa04b2bf23c0001ffac16f4b682df2ee0001ff7e0001fffd2b4f2762df41f241f2241f2241f2ecf90001ffd4f2262f491df72b60001ff21f2241f2cd7d2df071df27f4b2faffd2ca2df00f921df6b241f4c442df501df2aa00d0001ff62689df6089f501e6400320001ff6090df0090df0090df090df628d2df2cf4b8f56f053f6871df0605b600f6b4c0cbb0dfaa00c2bf2cfedf94b60bc0001ff05f582dfe7fb33df4ccf00c2e0001ff41f241f41f2b41f8b0001ff524a0001ff5fbf18bf5721f41f0f61df4d2df751dfe40001ffd03df100f6b4c401dfaa0d0e0fb7df2e0cd0e7f6e0001ff1e03c4dfcd030024d2dfcd7a1df513df091df06f500c4f0c4fc4f300f6b06af 124))) (by decide +kernel)
def Zdg : List Zh := Zk Zd 512 10 (unB 72 0x42080181804050200688080181804050200600330181804050200600500181804050200642180181804050200610180181804050200601510181804050200600270181804050200600310181804050200610031001804050200600032001804050200610032981804050200600031e818040502006000333818040502006100308018040502006 15)
def Zjw : List Nat := [906,4079,2861,2852,4093,3376,3994248,1113,2,4063,1561,926,7925888,16244248,3381,902]
set_option maxHeartbeats 0 in
lemma Zjx : Zc Ze Zdg := capStepP Zjw (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 896 (unW 0xac0df4aa641c40df0e49b486f085f4b9fbcf4e8f40407df94450f2b17f4404e0001ff2e41db0001ff44c721ef9450f2d0001ff50f56f21f442f0001ff4105b99f46b4c3f0001ff250001ff19c0df1aa19b153f085f1b9fab0001ff18af1410fd50f2be3f110272df1e162f9150fcd0001ff50f21f1571df114c4cfd6b14c1aa0922f8cf22f59cfedf05f16f569059fd54b50f57b9c50df99c50df99c50df59c50df2b9779774b50f719f79709359fd54b50f50b2dfc21df6b9c50df4c942df70c4d0dfaa000cec0c37f0b0f7f0001ff640040e050f07b00cb52dfc40df40c40df90c40df0e02b474477050f756f400400366f099fb51df1e06b004c07aa0e0520df900de0001ff92e0c9f00d311ef0e050f3ee0001ff93e099b0d4f6f0001ff50f56f0f71df93b6edf9006b06af8c0df9aa010110df990e7f986f916f0c0001ff9040cf5311ef50f34e0001ff992b0e91ec9719f94a0001ff50fcd0001ff50f21f907e0001ff93deedf916b96afd01dfaa9e0fc7df0050f07b3003fc7df030030e0709fc7df5050f0e030e054f54f33054f54f3303036b354f34c03aa000c16f0ec700001ff6900900acf050f07b3520df93520df93520df03520df0723df972cf99b1c0001ff050f2b0001ffb6f03520df008bd4f330b6edf761df33032d0001ff036b3520df36af03aa090c27f9eccb0001ff6909b95311ef192dfc13df50f982df7b3110df93110df93110df110df3110df2b9779771d0001ff50f7430001ff73709339332e0001ff37e0001ff36b336af842df36c0df4aa01080e480cf406f2df44b4b64404fd6cf4b40d4f0e42b0d0001ff0e4bb8df62f0b0001ff41b0f445d1df4b4421f406cfd4d9f410cf6b4cb01dfaa00ac0d000d0d89f8b66ac08b8b660e08b0b4f0ac57b0880df50880df0e08e4fac553f813df7507b1df0d600880dfcd0ac500351e06b004c04cf5c0df1aa010a60df1218f90001ff204f2df12210fd14b7f06e0001ff0e12b3c3c1162f802df24801ef4b121f101fd116b4c13731ef3731efaa2b1ac0dac24bac20222f3e0001ff22f24ac092df61024b7f22aca60df7b23c3ca60df22a60df2241ac8b0001ffac224801efc9f6b1df2121f22a60df2513dfac101324b2416b214c1a01df2aa00ac2000d2f6f6ac056f56f660e0b7f0b4f0ac57b0b60df20b60df0e08313dfac2a60df27205b1df26002cd0ac500321e06b004c020c4c0dfaa0100cb0f4b98c9f4b00c19f4b8fc0001ff4b5b0fd40a0001ff43f30c7e0001ffa30dfa30df2ba30dfa30df62feaf5c1b0f4b70a0001ff4b4b1df21fa30df03fd98f4b16bd53dffe0001ff 119))) (by decide +kernel)
def Zdh : List Zh := Zk Zd 512 10 (unB 73 0x30801804050b012000000c0c0202838090000c0c020283808098000003078180a0400c0003078180e0502006000000c0c1702810030000006061b01408018000003030f80a0400c00e201818040502006002200c0c0202810034c82006060101408019081003030080a0400c960801818040502006 13)
def Zjy : List Nat := [906,911,902,4079,4063,16244248,3376,327,3381,1113,3993988,32,4093,3364,1561,2852]
set_option maxHeartbeats 0 in
lemma Zjz : Zc Ze Zdh := capStepP Zjy (by decide +kernel) Zad (Zj 154 708 0 (Zb Zg 570 (unW 0xea31ef06af0e00c4e05011efbe0910df1e098f4e027f5c073f0700e43df1e052f00731efce0df08e4f32f1e0910df0910df1e097f1e00111ef00b0f707553df0011f7011f70731efbe0df00c2dd080e0910df0910df1e0572f1e00111ef0009f72a8f0709d70011f2011f272f77286f85f77000111ef00111ef07283f83f68b69c4af68b6140df4af68b8b64af4af743df8b0001ff68b68eb1df140df11f4af643df2cf68b8b69c541df6b140df4afe42df11fcf0df83f83ff6f6546fe3f669c6833df2b4f252852df4af9c24af2140df24af28b33df2629c2db1df2543df2391df2211f2cda33df569b741df57f69c2a4f933dfb31df26b24afd42df11f21731ef1731ef66cf72f68b66230df850df6850df850df68b9b76767230df11f7533df2cf6441df68b6b230df850dfc42df11f783f83f69cdd68b663440df3440df440df38b033dfdb0001ff69b1df68b311f440df38edff23df36368b36b33b42df11f383f83f69c72f68b663d00df3d00dfd00df38b811f7611f7611f7311f7a23df363636b33a42df11f383f83f008b665b0689dffd2df0e65b005b006007b0280df607cf90280df00a3f065b7697cf5065b0011f280df0035b07cf5b00a3f006b0e011f5ba90df083f83f003e0001ff1e09c9ccd0e08af1e0cd0e07b0772df1e0cd3e01cd2f1df2e052f00fd2e06b3e0dc0df183f83fef0001ff14b9c9c4b1a3fa3f410fd2b32f110672df1e162f914b21f1154f54f101fd6b1cc0df983f83f001c50df990dd0001ff94bcfedf94b49bf5b0fd2b904e0001ff1e91112df9762f95c4b21f99106cfd6b4c0001ffbc0df183f83f18132f185f1b9f9c9cbcfe8f14fd42b17f0e1472df2e162f912d0001ff21f11181df1e1fd16b1 80))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZrU : List Zh := (((ZfL ++ (ZfM ++ ZfN)) ++ ((ZfO ++ ZfP) ++ (ZfQ ++ ZfR))) ++ (((ZfS ++ ZfT) ++ (ZfU ++ Zdd)) ++ ((Zde ++ Zdf) ++ (Zdg ++ Zdh))))
set_option maxRecDepth 16384 in
lemma Zjk : Zc Ze ZrU := (Za (Za (Za Zow (Za Zoy ZoA)) (Za (Za ZoC ZoE) (Za ZoG ZoI))) (Za (Za (Za ZoK ZoM) (Za ZoO Zjr)) (Za (Za Zjt Zjv) (Za Zjx Zjz))))
def ZfV : List Zh := Zk Zd 512 11 (unB 58 0x329818040502006c2006010140801b0301c040502006c0c23010140801b030ac040502006c0c02148140801b030084a0502006c0c02028580801b030080a0406806c0c02028101201b030080a0428806c0c02028100212b030080a04008dec0c02028100211b030080a0400852 15)
def ZoP : List Nat := [906,292,3494,1113,3381,14113808,522,4063,3571,3573,2982,7925888,911,4079,3993988,3896]
set_option maxHeartbeats 0 in
lemma ZoQ : Zc Ze ZfV := capStepP ZoP (by decide +kernel) Zjk (Zj 154 223 0 (Zb Zg 921 (unW 0xd09a0001ff0d07af0d608b02c1df2c1df550001ff1e079f960df7b01acdf1acdf960df00960df0e0fc0001ffb85df16fb75df0d8af0d397df600b85df960df016f0d088f88facf3e088f00b85dfaa0df0d032f0d0d9f0d608b0750001ff0006fdf0079f030df7b0030df00030df0e0ec0001ff17f0d053f0d08af0d600030df0297df16f287df0dbc0df0297df0e0297df0871df09a0df995dfec0d0d52fc9f53f7af0d8c30001ff88bf8be8f8e9f040df79f490df7af0d490df490df7b040df490df490df040df490df9b1c0001ffd7f7af0d8b10001ffd7fad0001ff8920001ffcd0001ffe10001ff040df490dfad1df5f0001ff700001ff251df0d7af8c0df37fb41df8100001ff241df410001ff040df88f490df821df7a0df67af9b8b69b8b8b628f67f28f66ff4df8b8b66d40df79fe40df6e40dfe40df7b69aedf9aedfe40df8b6e40df8b6711efdb0001ffb8f397df628f17fb73df8b620001ff8b798dfd40dfe40df1f0001ff37f653f8b6b10001ff8b8b68bd40df88fe40df6711ef721df6a0dfcd11efcd11ef07af9b8b09b8b8b026f08b6002c1df0079fb20df0b20df07b09aedf9aedfb20df06c2df008b0001ffb8f028f86f8b0b71dfb71dfc9f8b8b600b20df6acdf02cf297df00005df8b8cf0088f0088f5a0df9a5df07afdd993df32f8b8b02c1df00d097f0079f980df0980df06c2df007b0980df0f0fdfeafb8f028ff20001ffff4df8b06711ef6711ef37fbc0001ff19f00980dfad1df0410001ff0e0ff4df06acdf6acdf7bf0d7f0088f003a0df08140001ff62c1df0f05df0d8b00c0001ff672f0079f080df0080df002c1df07b0080df09bfb8f028f030001ff62c1df0397df397dfbd0001ff619f00080df0510001ff06fdf002c1df00297df297dff31df0d7f0088f0053f8c90df07afddb30001ff1e079f710df0710df0e0bc0001ff08ec0d028fec28f08b0d9cdf470001ffd9cdf07b0710df0fafcb1dfb8f0cb1dfcb1df28fd40001ff6711ef4d0001ff00cb1df710df82ddf03d0df871df0e085f00710df0bb1df9b37fb00001ff9a5df05f7af57f52fa4f97f32f2bfe10df79fd60dfe10dfd60dfd60dfe10dfd60dff8edf8ececb85dfb0f28f772fb71df7f72dfe10df70dd9f7af660001ff7af78bfaf850001ff77be10dfd60df7ad1df2c0001ff240001ff9c0001ffb30001ff1d0001ff230001ffe10df88fd60dfcb1df360001ff782ddf82ddfd9f7e0001ff520001ff728f0d826f32f470001ff85f0d28f2bf910df79f750df28f0d750df750df910df750dfe3f72f7b75df0d05f0d010001ffb71df7f72df910df7ce0001ffa4f2f0df70f0001ff8ba4f66fe60001ff77b910df750df7ca0001ff050001ffbb0001ff0d28fe40001ffbcf540001ff910df88f750dfcb1df4f0df785d0001ffeaf4d0001ff330001ff707afddd9cdf8b002c1df0079fa40df0a40df06c2df000cb71df70b71dfb71df28f7b73df8b700001ff8b0b71df7bf0001ff9b800d0ccf07b0a40df00130001ff0e0d9cdf0088f00b71df7e11df0d30001ff09a5df05f7af57f52fa4f97f32f570001ff379f340df3340df340df3340dff0fdf66f570001ffe7f28f97f32fb60001ff3340df9d1df9bb0fec297dfb0f3f90001ff560001ff3388f357f88f30d19f4c0df3271df8b85f0a0001ff010001ff37b3340df34d0001ff2b0001ff850001ff307afdd807af00379ff20df3f20df030ec8028fdde4f03f20df6acdf03287df0db8f007b0df3388f3088f3561df027f38b0310001ff37b3f20df3221df0360001ff307afe4f8bff4df09b00379f420df3420df03420df0b0f8028f88bd9cdf03420df083097f3005df8bdd03420df31c0df03461df86f830d0610001ff34711ef7b4711ef3420df36711ef4e0001ff6711efe8fe60001ff332f7af97fe7f97f32ff60001ff7b79f3e7b53fb0f7b85dfb0f28f757fb71df7f72df7b7bb0f88f3b0f88f388f2bf37b88f7bbb1df9b37f1a0df361dfe7f97f30d32ff90df3171df8b85fe3fb0f31e7b 182))) (by decide +kernel)
def ZfW : List Zh := Zk Zd 512 11 (unB 63 0x42018180405020064203030080a0400c2006060101408018c00c0c0202810030310018040502006 5)
def ZoR : List Nat := [906,3901,4093,2,4079,2852,16244248,3376,521,4063,1113,7925888,926,97,3993988,3364]
set_option maxHeartbeats 0 in
lemma ZoS : Zc Ze ZfW := capStepP ZoR (by decide +kernel) Zjk (Zj 154 223 0 (Zb Zg 295 (unW 0x995df19f0d0d8b02c1df2c1dffaf069a5df0e07b0890df009a5df890df0890df0e00d0f20001ff0d7d0001ff9a5dfda0001ff00dff4df600890df0d005f009a5df1b0001ff0e0eaedf0c6fdf0049f00b0df8b688b32f6652fd4f993dfa4f0e8b667b6d7f8bb80df8b610df52fb80df6b80dfb80df6b80df8b8b6030001ff8b6d0001ff52f19f6d4ff1ddf68b610dfb80df8b688b000001ff8b761df52f19f6020001ff8b6eaedf8bc6fdf610dfb80df49fbf0001ffb9f0cb90df0dd4f0cec0c960001ff3af9b360001ff8b1b0001ff0c150001ff3b0001fff0fdf650001fffa0001ff86f7b2b0cb9f7e2bf8edf8ec430001ffcd0001ffe3f430001ffff4dfcd0001ffe6fdfee0df0e2b53fa61df0c000001ff661dff0fdf200001ffd51df600001ff341dfeaedf510001ffc6fdf2b2b49f6f0001ff53fea0df0d0e3f00b8f8b0ff4dfff4df350001ff097f0e07b0740df00740df0740df0e06d0001ff00c430001ff3d0001ffd4f0330001ffff4df5e0001ff00740df9d1df9bb0f1b0001ff06acdf00eaedf0c6fdf0740df082ddf0da0df8b04cf8b00d8b60f05df0d8b00580df7b0940001ff8b580df00580df06d6df000d0001ffe7f8b0b0f8b08af0d8b600580df079f27f8b088b85f1e0eaedfeaedfb9f0c6fdf0049f037f 60))) (by decide +kernel)
set_option maxRecDepth 16384 in
def ZrV : List Zh := (ZfV ++ ZfW)
set_option maxRecDepth 16384 in
lemma ZrW : Zc Ze ZrV := (Za ZoQ ZoS)
def ZrX : List Zh := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
def ZrY : List Nat := [1042,911,906,3543,2982,926,1113,16244248,3381,552,327,3571,7925888,3559,4093,3993988]
set_option maxHeartbeats 0 in
lemma ZrZ : Zc Ze ZrX := capStepP ZrY (by decide +kernel) ZrW (Zj 154 20 0 (Zb Zg 34 (unW 0x86f67f32f67f86f09f7b220df7b220df220df7b220dfa4f97f32f2dddf67f86f470001ff7b6dbdf220df85f69fa4f97f32f67f7b7b2df220df86fc7f 8))) (by decide +kernel)
lemma Zsa : Zc Ze [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := ZrZ

def T_raw : Nat := 15046614316263625011
def wit : Circuit := ⟨[⟨.or, [1,5]⟩, ⟨.and, [1,4]⟩, ⟨.and, [4,5]⟩, ⟨.not, [7]⟩, ⟨.and, [3,9]⟩, ⟨.or, [8,10]⟩, ⟨.and, [11,9]⟩, ⟨.and, [12,0]⟩, ⟨.and, [11,2]⟩, ⟨.not, [14]⟩, ⟨.and, [15,6]⟩, ⟨.or, [16,13]⟩, ⟨.not, [17]⟩], 18⟩
lemma wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
lemma wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := Zjo wit_legal (by decide +kernel)
lemma upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
lemma lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact Zdu (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 0) (p1 := 2) (p2 := 14) (p3 := 15) (by decide +kernel) (by decide +kernel) stop_B (by change ZY true stop_R stop_T 10; exact stop_L) (by decide) Zsa h hlt

end PEqualNP.Outside.V_meta_127475__k13_aux

theorem PEqualNP.Outside.V_meta_127475__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046614316263625011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15046614316263625011 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_127475__k13_aux.upper, PEqualNP.Outside.V_meta_127475__k13_aux.lower⟩
