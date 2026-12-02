import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_128675__k13_aux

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
def flipOp (d : Nat) : Nat := if d = 2 then 3 else if d = 3 then 2 else d
theorem allowed_four {u d} (h : allowed u d) : d = 0 ∨ d = 1 ∨ (u = true ∧ d = 2) ∨ (u = true ∧ d = 3) := by
  rcases h with h | ⟨h, j⟩
  · omega
  · have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with h1 | h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl ⟨h, h1⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, h1⟩))
theorem bin_flip {u d} (h : allowed u d) (a b : Sig) : bin d a b = bin (flipOp d) b a := by
  rcases allowed_four h with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp only [bin, flipOp, Nat.reduceEqDiff, ite_false, ite_true, BitVec.and_comm, BitVec.or_comm]
theorem flip_flip {u d} (h : allowed u d) : allowed u (flipOp d) ∧ flipOp (flipOp d) = d := by
  rcases allowed_four h with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · exact ⟨Or.inl (by decide), rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
  · refine ⟨Or.inr ⟨hu, by decide⟩, rfl⟩
def Live (u : Bool) (target : Sig) : Nat → Finset Sig → Prop
  | 0, S => S = {target} ∧ proper target
  | k + 1, S => ∃ (U : Finset Sig) (a b : Sig) (d : Nat), allowed u d ∧ S = insert a (insert b U) ∧
      proper a ∧ proper b ∧ a ≠ b ∧
      bin d a b ∉ insert a (insert b U) ∧ Live u target k (insert (bin d a b) U)
theorem Live.stop {u} {target : Sig} (hp : proper target) : Live u target 0 {target} := ⟨rfl, hp⟩
theorem Live.binary {u} {target : Sig} {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
    (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)) :
    Live u target (k + 1) (insert a (insert b U)) :=
  ⟨U, a, b, d, hd, rfl, ha, hb, hab, hfresh, tail⟩
theorem Live.ind {u} {target : Sig} {motive : ∀ (k : Nat) (S : Finset Sig), Live u target k S → Prop}
    (stop : ∀ (hp : proper target), motive 0 {target} (Live.stop hp))
    (binary : ∀ {k : Nat} {U : Finset Sig} {a b : Sig} {d : Nat} (hd : allowed u d)
      (ha : proper a) (hb : proper b) (hab : a ≠ b)
      (hfresh : bin d a b ∉ insert a (insert b U)) (tail : Live u target k (insert (bin d a b) U)),
      motive k (insert (bin d a b) U) tail →
      motive (k + 1) (insert a (insert b U)) (Live.binary hd ha hb hab hfresh tail))
    {k : Nat} {S : Finset Sig} (h : Live u target k S) : motive k S h := by
  induction k generalizing S with
  | zero =>
    obtain ⟨rfl, hp⟩ := h
    exact stop hp
  | succ k ih =>
    obtain ⟨U, a, b, d, hd, rfl, ha, hb, hab, hf, tail⟩ := h
    exact binary hd ha hb hab hf tail (ih tail)
private lemma live_proper {u target k S} (h : Live u target k S) : ∀ a ∈ S, proper a := by
  induction h using Live.ind with
  | stop hp => exact fun a ha => (Finset.mem_singleton.mp ha).symm ▸ hp
  | binary hd ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha, hb, fun a h => ih a (Finset.mem_insert_of_mem h)⟩
private lemma live_size {u target k S} (h : Live u target k S) : S.card ≤ k + 1 := by
  induction h using Live.ind with
  | stop hp => simp only [Finset.card_singleton, Nat.zero_add, Nat.le_refl]
  | @binary k U a b d hd ha hb hab hf _ ih =>
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    omega
def bit (i : Row) (a : Sig) : Bool := a.getLsbD i.val
private lemma bit_zero (i) : bit i zero = false := by simp only [bit, zero]; exact Nat.zero_testBit _
private lemma bit_one (i) : bit i one = true := by simp only [bit, one, BitVec.getLsbD_allOnes, i.isLt, decide_true]
private lemma bit_neg (i) (a : Sig) : bit i (neg a) = !(bit i a) := by simp only [bit, neg, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
private lemma bit_bin (i d) (a b : Sig) : bit i (bin d a b) =
    (if d = 0 then bit i a && bit i b else if d = 1 then bit i a || bit i b else
      if d = 2 then bit i a && !(bit i b) else !(bit i a) && bit i b) := by
  unfold bin
  split_ifs <;> simp only [bit, BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not, i.isLt, decide_true, Bool.true_and]
theorem bit_ext {a b : Sig} (h : ∀ i, bit i a = bit i b) : a = b :=
  BitVec.eq_of_getLsbD_eq fun j hj => h ⟨j, hj⟩
def nrm (u : Bool) (a : Sig) : Sig := if u && bit 0 a then neg a else a
theorem nrm_false (a : Sig) : nrm false a = a := rfl
theorem nrm_bit (a : Sig) : bit 0 (nrm true a) = false := by
  cases h : bit 0 a <;> simp only [nrm, h, Bool.and_false, Bool.and_true, Bool.false_eq_true, ite_false, ite_true, bit_neg, Bool.not_true]
theorem nrm_id {u} {a : Sig} (h : bit 0 a = false) : nrm u a = a := by simp only [nrm, h, Bool.and_false, Bool.false_eq_true, ite_false]
theorem neg_neg' (a : Sig) : neg (neg a) = a := by simp only [neg, BitVec.not_not]
theorem nrm_neg (a : Sig) : nrm true (neg a) = nrm true a := by
  cases h : bit 0 a <;> simp only [nrm, bit_neg, h, Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false, Bool.false_eq_true, ite_true, ite_false, neg_neg']
theorem proper_neg {a : Sig} (h : proper (neg a)) : proper a := by
  refine ⟨?_, ?_⟩
  · rintro rfl; exact h.2 (by decide)
  · rintro rfl; exact h.1 (by decide)
theorem proper_nrm {u} {a : Sig} (h : proper (nrm u a)) : proper a := by
  unfold nrm at h
  split at h
  · exact proper_neg h
  · exact h
def prime (d : Bool) (a b : Sig) := if d then a ||| b else a &&& b
theorem bit_prime (i) (d : Bool) (a b : Sig) : bit i (prime d a b) =
    (if d then bit i a || bit i b else bit i a && bit i b) := by cases d <;> [simp only [prime, bit, Bool.false_eq_true, ite_false, BitVec.getLsbD_and]; simp only [prime, bit, ite_true, BitVec.getLsbD_or]]
theorem nrm_prime (d : Bool) (a b : Sig) :
    ∃ e, e < 4 ∧ nrm true (prime d a b) = bin e (nrm true a) (nrm true b) := by
  refine ⟨if d then (if bit 0 a then (if bit 0 b then 0 else 2) else (if bit 0 b then 3 else 1))
    else (if bit 0 a then (if bit 0 b then 1 else 3) else (if bit 0 b then 2 else 0)), ?_, ?_⟩
  · split_ifs <;> omega
  · apply bit_ext
    intro i
    cases d <;> cases ha : bit 0 a <;> cases hb : bit 0 b <;>
      simp only [nrm, bit_prime, ha, hb, bit_bin, bit_neg, Bool.and_true, Bool.and_false,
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
def Repr (u : Bool) (w : List Sig) (v : Sig) : Prop := represented w (nrm u v)
private lemma bin_laws (a : Sig) :
    bin 0 a one = a ∧ bin 1 a zero = a ∧
    bin 0 a zero = zero ∧ bin 1 a one = one ∧
    bin 0 a a = a ∧ bin 1 a a = a ∧ bin 2 a a = zero ∧ bin 3 a a = zero ∧ bin 2 a zero = a ∧
    bin 3 zero a = a ∧ bin 2 zero a = zero ∧ bin 3 a zero = zero ∧ bin 0 zero a = zero ∧ bin 1 zero a = a ∧
    bin 0 one a = a ∧ bin 1 one a = one := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply bit_ext <;> intro i <;>
    simp only [bit_bin, bit_zero, bit_one, Nat.reduceEqDiff, ite_false, ite_true,
      Bool.and_true, Bool.or_false, Bool.and_false, Bool.or_true, Bool.false_and, Bool.false_or,
      Bool.true_and, Bool.true_or, Bool.and_self, Bool.or_self, Bool.not_true, Bool.not_false, Bool.and_not_self, Bool.not_and_self]
private lemma neg_laws : neg zero = one ∧ neg one = zero := by decide
private lemma operand_cases {w : List Sig} {a : Sig} (h : represented w a) :
    a = zero ∨ a = one ∨ a ∈ w ∧ proper a := by
  by_cases hz : a = zero
  · exact Or.inl hz
  by_cases ho : a = one
  · exact Or.inr (Or.inl ho)
  exact Or.inr (Or.inr ⟨h.resolve_right (fun x => x ⟨hz, ho⟩), hz, ho⟩)
def witness (u : Bool) (w : List Sig) (z : Sig) : Prop :=
  ∃ d a b, allowed u d ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ z = bin d a b
private lemma bin_rep {u w a b} (d : Nat) (hd : allowed u d) (ha : represented w a) (hb : represented w b)
    (no : u = true → a ≠ one ∧ b ≠ one) :
    represented w (bin d a b) ∨ witness u w (bin d a b) := by
  have rz : represented w zero := Or.inr (fun h => h.1 rfl)
  have ro : represented w one := Or.inr (fun h => h.2 rfl)
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16⟩ := bin_laws a
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16⟩ := bin_laws b
  by_cases he : a = b
  · subst b
    left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a5.symm ▸ ha
    · exact a6.symm ▸ ha
    · exact a7.symm ▸ rz
    · exact a8.symm ▸ rz
  rcases operand_cases ha with rfl | rfl | ⟨ham, hap⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact b13.symm ▸ rz
    · exact b14.symm ▸ hb
    · exact b11.symm ▸ rz
    · exact b10.symm ▸ hb
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact b15.symm ▸ hb
    · exact b16.symm ▸ ro
    · exact absurd rfl (no hu).1
    · exact absurd rfl (no hu).1
  rcases operand_cases hb with rfl | rfl | ⟨hbm, hbp⟩
  · left
    rcases allowed_four hd with rfl | rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact a3.symm ▸ rz
    · exact a2.symm ▸ ha
    · exact a9.symm ▸ ha
    · exact a12.symm ▸ rz
  · left
    rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
    · exact a1.symm ▸ ha
    · exact a4.symm ▸ ro
    · exact absurd rfl (no hu).2
    · exact absurd rfl (no hu).2
  exact Or.inr ⟨d, a, b, hd, ham, hbm, hap, hbp, he, rfl⟩
theorem norm_ne_one (a : Sig) : nrm true a ≠ one := by
  intro h
  have := nrm_bit a
  rw [h, bit_one] at this
  exact Bool.noConfusion this
theorem prime_rep {u w a b} (d : Bool) (ha : Repr u w a) (hb : Repr u w b) :
    Repr u w (prime d a b) ∨ witness u w (nrm u (prime d a b)) := by
  cases u
  · have e : prime d a b = bin (if d then 1 else 0) a b := by cases d <;> rfl
    have h := bin_rep (u := false) (if d then 1 else 0) (Or.inl (by split <;> omega)) ha hb (fun h => Bool.noConfusion h)
    unfold Repr
    simp only [nrm_false] at h ⊢
    rwa [e]
  · obtain ⟨e, he, eq⟩ := nrm_prime d a b
    unfold Repr
    rw [eq]
    exact bin_rep e (Or.inr ⟨rfl, he⟩) ha hb (fun _ => ⟨norm_ne_one a, norm_ne_one b⟩)
theorem repr_const {u w} {v : Sig} (h : v = zero ∨ v = one) : Repr u w v := by
  refine Or.inr fun hp => ?_
  have := proper_nrm hp
  rcases h with rfl | rfl
  · exact this.1 rfl
  · exact this.2 rfl
private lemma get_rep {u} (w : List Sig) (i : Nat) : Repr u (w.map (nrm u)) (w.getD i zero) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : w[i]? with
  | none => exact repr_const (Or.inl rfl)
  | some a => exact Or.inl (List.mem_map_of_mem (List.mem_of_getElem? h))
theorem repr_neg {w a} (h : Repr true w a) : Repr true w (neg a) := by
  unfold Repr
  rwa [nrm_neg]
def isNot (g : Gate) : Bool := match g.op with
  | .not => true
  | _ => false
private lemma gate_rep (u : Bool) (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (mono : u = false → isNot g = false) :
    Repr u (w.map (nrm u)) (gv w g) ∨ (isNot g = false ∧ witness u (w.map (nrm u)) (nrm u (gv w g))) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
  obtain ⟨ho, hl⟩ := h
  have prim (d : Bool) : Repr u (w.map (nrm u)) ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one)) ∨
      witness u (w.map (nrm u)) (nrm u ((l.map (fun i => w.getD i zero)).foldr (prime d) (if d then zero else one))) := by
    have unit (v : Sig) : prime d v (if d then zero else one) = v := by
      apply bit_ext
      intro i
      cases d <;> [simp only [ite_false, Bool.false_eq_true, bit_prime, bit_one, Bool.and_true]; simp only [ite_true, bit_prime, bit_zero, Bool.or_false]]
    cases l with
    | nil => exact Or.inl (repr_const (by cases d <;> [exact Or.inr rfl; exact Or.inl rfl]))
    | cons i l =>
      cases l with
      | nil =>
        simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
        exact Or.inl (get_rep w i)
      | cons j l =>
        cases l with
        | cons a l => simp only [List.length_cons] at hl; omega
        | nil =>
          simp only [List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, unit]
          exact prime_rep d (get_rep w i) (get_rep w j)
  rcases ho with rfl | rfl | rfl
  · exact (prim false).imp id (fun h => ⟨rfl, h⟩)
  · exact (prim true).imp id (fun h => ⟨rfl, h⟩)
  · cases u
    · exact Bool.noConfusion (mono rfl)
    left
    cases l with
    | nil => exact repr_const (Or.inr (by simp only [gv, List.map_nil, List.headD_nil, neg_laws]))
    | cons i l => exact repr_neg (get_rep w i)
private lemma pull_gate {u target} {w : List Sig} {z : Sig} {k S c} (h : Live u target k S)
    (hz : represented w z ∨ (c = 1 ∧ witness u w z)) (sub : ∀ a ∈ S, a ∈ w ++ [z]) :
    ∃ k' S', k' ≤ k + c ∧ Live u target k' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k, S, by omega, h, ?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := List.mem_append.mp (sub a ha) |>.imp id List.mem_singleton.mp
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := live_proper h z hm
      rcases hz with hr | ⟨rfl, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase (bin d a b)
        have ht : Live u target k (insert (bin d a b) U) := (Finset.insert_erase hm).symm ▸ h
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
        exact ⟨_, _, Nat.le_refl _, Live.binary hd pa pb hab hf ht, fun v hv => by rcases Finset.mem_insert.mp hv with rfl | hv; exact ha; rcases Finset.mem_insert.mp hv with rfl | hv; exact hb; exact hu v hv⟩
  · refine ⟨k, S, by omega, h, ?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    exact (List.mem_append.mp (sub a ha)).resolve_right (fun h => hn (List.mem_singleton.mp h))
private lemma b_read (i) (w : List Sig) (j : Nat) :
    (w.map (bit i)).getD j false = bit i (w.getD j zero) := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases w[j]? with
  | none => exact (bit_zero _).symm
  | some a => rfl
private lemma run_bit (i) (g : Gate) (w : List Sig)
    (hg : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    bit i (gv w g) = g.op.eval (g.inputs.map fun j => (w.map (bit i)).getD j false) := by
  obtain ⟨o, l⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hg
  simp only [gv, b_read]
  rcases hg with rfl | rfl | rfl
  · induction l with
    | nil => exact bit_one _
    | cons a l ih =>
      change bit i (prime false _ _) = (_ && _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) && x) ih
  · induction l with
    | nil => exact bit_zero _
    | cons a l ih =>
      change bit i (prime true _ _) = (_ || _)
      rw [bit_prime]; exact congrArg (fun x => bit i (w.getD a zero) || x) ih
  · cases l with
    | nil =>
      change bit i (neg zero) = !false
      rw [bit_neg, bit_zero]
    | cons a l => exact bit_neg _ _
private lemma execute_bits (gs : List Gate) (i) (w : List Sig)
    (hg : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp)) :
    (execute gs w).map (bit i) =
    gs.foldl (fun (l : List Bool) g => l ++ [g.op.eval (g.inputs.map fun j => l.getD j false)]) (w.map (bit i)) := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    change (execute gs (w ++ [gv w g])).map _ = _
    rw [ih _ (fun a ha => hg a (List.mem_cons_of_mem _ ha))]
    simp only [List.foldl_cons, List.map_append, List.map_singleton, run_bit i g w (hg g (List.mem_cons_self ..))]
abbrev Wire (R : Type) := R → Bool
def inv {R} (a : Wire R) : Wire R := fun r => !(a r)
def combine {R} (isOr : Bool) (a b : Wire R) : Wire R :=
  if isOr then fun r => a r || b r else fun r => a r && b r
def comb {R} (d : Nat) (a b : Wire R) : Wire R :=
  if d = 0 then combine false a b else if d = 1 then combine true a b else
    if d = 2 then combine false a (inv b) else combine false (inv a) b
def Constant {R} (a : Wire R) : Prop := ∃ b : Bool, a = fun _ => b
noncomputable def cost {R} (a : Wire R) : Nat := by
  classical exact if Constant a then 1 else 0
noncomputable def mass {R} (xs : List (Wire R)) : Nat := (xs.map cost).sum
def Available {R} (u : Bool) (pool : List (Wire R)) (v : Wire R) : Prop :=
  v ∈ pool ∨ Constant v ∨ (u = true ∧ inv v ∈ pool)
def supply {R} (u : Bool) (pool xs : List (Wire R)) := ∀ a ∈ xs, Available u pool a
def Reach {R} (u : Bool) (roots : List (Wire R)) : Nat → List (Wire R) → Prop
  | 0, b => b = roots
  | p + 1, c => ∃ (op : Bool) (bank : List (Wire R)) (a b : Wire R), Reach u roots p bank ∧ Available u bank a ∧
      Available u bank b ∧ c = combine op a b :: bank
theorem Reach.start {R u} {roots : List (Wire R)} : Reach u roots 0 roots := rfl
theorem Reach.two {R u} {roots : List (Wire R)} {p bank a b} (op : Bool) (h : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) : Reach u roots (p + 1) (combine op a b :: bank) :=
  ⟨op, bank, a, b, h, ha, hb, rfl⟩
theorem Reach.ind {R u} {roots : List (Wire R)} {motive : ∀ p bank, Reach u roots p bank → Prop}
    (start : motive 0 roots Reach.start)
    (two : ∀ {p bank a b} (op : Bool) (h : Reach u roots p bank) (ha : Available u bank a)
      (hb : Available u bank b), motive p bank h →
      motive (p + 1) (combine op a b :: bank) (Reach.two op h ha hb))
    {p bank} (h : Reach u roots p bank) : motive p bank h := by
  induction p generalizing bank with
  | zero => obtain rfl := h; exact start
  | succ p ih => obtain ⟨op, bank, a, b, h, ha, hb, rfl⟩ := h; exact two op h ha hb (ih h)
def kept {α : Type} (save : Bool) (x : α) (xs : List α) := if save then x :: xs else xs
def Run {R} (u : Bool) (goal : Wire R) : Nat → List (Wire R) → Prop
  | 0, zs => List.Perm [goal] zs
  | s + 1, zs => ∃ (op : Nat) (ka kb : Bool) (a b : Wire R) (rest : List (Wire R)), allowed u op ∧ (a :: b :: rest).Perm zs ∧
      Run u goal s (comb op a b :: kept ka a (kept kb b rest))
theorem Run.stop {R u} {goal : Wire R} : Run u goal 0 [goal] := List.Perm.refl _
theorem Run.perm {R u} {goal : Wire R} {s : Nat} {xs zs : List (Wire R)} (p : xs.Perm zs)
    (h : Run u goal s xs) : Run u goal s zs := by
  cases s with
  | zero => exact List.Perm.trans h p
  | succ s => obtain ⟨op, ka, kb, a, b, rest, hd, q, h⟩ := h; exact ⟨op, ka, kb, a, b, rest, hd, q.trans p, h⟩
theorem Run.two {R u} {goal : Wire R} {s : Nat} {a b : Wire R} {rest : List (Wire R)} (op : Nat) (hd : allowed u op) (ka kb : Bool)
    (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))) : Run u goal (s + 1) (a :: b :: rest) :=
  ⟨op, ka, kb, a, b, rest, hd, List.Perm.refl _, h⟩
theorem Run.ind {R u} {goal : Wire R} {motive : ∀ s ws, Run u goal s ws → Prop}
    (stop : motive 0 [goal] Run.stop)
    (perm : ∀ {s xs zs} (p : List.Perm xs zs) (h : Run u goal s xs), motive s xs h → motive s zs (Run.perm p h))
    (two : ∀ {s a b rest} (op : Nat) (hd : allowed u op) (ka kb : Bool) (h : Run u goal s (comb op a b :: kept ka a (kept kb b rest))),
      motive s _ h → motive (s + 1) (a :: b :: rest) (Run.two op hd ka kb h))
    {s ws} (h : Run u goal s ws) : motive s ws h := by
  induction s generalizing ws with
  | zero => exact perm h Run.stop stop
  | succ s ih => obtain ⟨op, ka, kb, a, b, rest, hd, p, h⟩ := h; exact perm p (Run.two op hd ka kb h) (two op hd ka kb h (ih h))
theorem mass_cons {R} (a : Wire R) (xs) : mass (a :: xs) = cost a + mass xs := by simp only [mass, List.map_cons, List.sum_cons]
theorem mass_kept {R} (a : Wire R) (xs) (k : Bool) : mass xs ≤ mass (kept k a xs) := by
  cases k; exact Nat.le_refl _; exact Nat.le_add_left ..
theorem inv_constant {R} {a : Wire R} (h : Constant a) : Constant (inv a) := by obtain ⟨v, rfl⟩ := h; exact ⟨!v, rfl⟩
theorem inv_inv' {R} (a : Wire R) : inv (inv a) = a := by funext r; simp only [inv, Bool.not_not]
theorem cost_inv {R} (a : Wire R) : cost (inv a) = cost a := by
  have : Constant (inv a) ↔ Constant a := ⟨fun h => inv_inv' a ▸ inv_constant h, inv_constant⟩
  by_cases h : Constant a
  · simp only [cost, h, this.mpr h, ite_true]
  · simp only [cost, h, show ¬Constant (inv a) from fun x => h (this.mp x), ite_false]
theorem avail_inv {R u} {bank : List (Wire R)} {a} (hu : u = true) (h : Available u bank a) : Available u bank (inv a) := by
  rcases h with h | h | ⟨_, h⟩
  · exact Or.inr (Or.inr ⟨hu, (inv_inv' a).symm ▸ h⟩)
  · exact Or.inr (Or.inl (inv_constant h))
  · exact Or.inl h
theorem both_constant {R} {a b : Wire R} (op) (h : Constant a) (g : Constant b) : Constant (combine op a b) := by
  obtain ⟨v, rfl⟩ := h; obtain ⟨w, rfl⟩ := g; cases op <;> exact ⟨_, rfl⟩
theorem from_constant {R u} (op) {a b : Wire R} {bank}
    (h : Constant a ∨ Constant b) (ha : Available u bank a) (hb : Available u bank b) : Available u bank (combine op a b) := by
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
theorem available_cons {R u} {bank v} (w : Wire R) (h : Available u bank v) : Available u (w :: bank) v :=
  h.imp (List.mem_cons_of_mem _) (Or.imp id (And.imp id (List.mem_cons_of_mem _)))
theorem extend_two {R u} (roots : List (Wire R)) {p bank a b} (op) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (combine op a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (combine op a b) := by
  classical
  by_cases c : Constant a ∨ Constant b
  · refine ⟨p, bank, hp, from_constant op c ha hb, fun _ h => h, ?_⟩
    by_cases ca : Constant a <;> by_cases cb : Constant b
    · simp only [cost, ca, cb, both_constant op ca cb, ite_true]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · simp only [cost, ca, cb, ite_true, ite_false]; omega
    · exact False.elim (c.elim ca cb)
  · have ca : ¬Constant a := fun h => c (Or.inl h)
    have cb : ¬Constant b := fun h => c (Or.inr h)
    refine ⟨p + 1, _, Reach.two op hp ha hb, Or.inl (List.mem_cons_self ..), fun _ h => available_cons _ h, ?_⟩
    simp only [cost, ca, cb, ite_false]; omega
theorem comb_prime {R u} {bank : List (Wire R)} {d a b} (hd : allowed u d) (ha : Available u bank a) (hb : Available u bank b) :
    ∃ op x y, comb d a b = combine op x y ∧ Available u bank x ∧ Available u bank y ∧ cost x = cost a ∧ cost y = cost b := by
  rcases allowed_four hd with rfl | rfl | ⟨hu, rfl⟩ | ⟨hu, rfl⟩
  · exact ⟨false, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨true, a, b, rfl, ha, hb, rfl, rfl⟩
  · exact ⟨false, a, inv b, rfl, ha, avail_inv hu hb, rfl, cost_inv b⟩
  · exact ⟨false, inv a, b, rfl, avail_inv hu ha, hb, cost_inv a, rfl⟩
theorem extend_comb {R u} (roots : List (Wire R)) {p bank a b} (d) (hd : allowed u d) (hp : Reach u roots p bank)
    (ha : Available u bank a) (hb : Available u bank b) :
    ∃ q next, Reach u roots q next ∧ Available u next (comb d a b) ∧
      (∀ v, Available u bank v → Available u next v) ∧ q + cost a + cost b ≤ p + 1 + cost (comb d a b) := by
  obtain ⟨op, x, y, e, hx, hy, cx, cy⟩ := comb_prime hd ha hb
  rw [e, ← cx, ← cy]
  exact extend_two roots op hp hx hy
theorem mem_kept {α : Type} {k : Bool} {x a : α} {xs} (h : x ∈ kept k a xs) : x = a ∨ x ∈ xs := by
  cases k; exact Or.inr h; exact List.mem_cons.mp h
theorem contraction {R u} {goal : Wire R} (nc : ¬Constant goal) {s ws}
    (h : Run u goal s ws) (roots : List (Wire R)) {p bank}
    (hp : Reach u roots p bank) (hs : supply u bank ws) :
    ∃ q next, Reach u roots q next ∧ Available u next goal ∧ q + mass ws ≤ p + s := by
  classical
  induction h using Run.ind generalizing p bank with
  | stop => exact ⟨p, bank, hp, hs _ (List.mem_cons_self ..), by simp only [mass, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, cost, nc, ite_false]; omega⟩
  | perm eq _ ih =>
    have hsub : supply u bank _ := fun v hv => hs v (eq.mem_iff.mp hv)
    obtain ⟨q, W, hW, hv, hl⟩ := ih hp hsub
    exact ⟨q, W, hW, hv, by simpa only [mass, ← (eq.map cost).sum_eq] using hl⟩
  | @two s a b rest op hd ka kb _ ih =>
    obtain ⟨r, T, hT, hz, inc, le⟩ := extend_comb roots op hd hp (hs a (List.mem_cons_self ..)) (hs b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
    have ht : supply u T (comb op a b :: kept ka a (kept kb b rest)) := by
      intro v h
      rcases List.mem_cons.mp h with rfl | hh
      · exact hz
      · apply inc v; apply hs
        rcases mem_kept hh with rfl | hh
        · exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem _ (List.mem_cons.mpr (mem_kept hh))
    obtain ⟨q, W, hW, hv, hl⟩ := ih hT ht
    have hlen := mass_kept a (kept kb b rest) ka
    have hlen' := mass_kept b rest kb
    rw [mass_cons] at hl
    refine ⟨q, W, hW, hv, ?_⟩
    rw [mass_cons, mass_cons]
    omega
def observe (a : Sig) : Wire Row := fun r => bit r a
def table (f : Wire Row) : Sig := (BitVec.ofBoolListLE (List.ofFn f)).cast (List.length_ofFn)
theorem bit_table (f : Wire Row) (r : Row) : bit r (table f) = f r := by
  simp only [bit, table, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_ofFn, r.isLt, dite_true, Option.getD_some]
theorem table_observe (v : Sig) : table (observe v) = v := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj; exact bit_table (observe v) ⟨j, hj⟩
theorem observe_table (f : Wire Row) : observe (table f) = f := by funext r; exact bit_table f r
theorem obs_neg (a : Sig) : observe (neg a) = inv (observe a) := by funext r; exact bit_neg _ _
theorem obs_bin (d : Nat) (a b : Sig) : observe (bin d a b) = comb d (observe a) (observe b) := by
  funext r; simp only [observe, bit_bin, comb]; split_ifs <;> rfl
theorem map_kept {α β : Type} (f : α → β) (d : Bool) (a : α) (l : List α) :
    (kept d a l).map f = kept d (f a) (l.map f) := by cases d <;> rfl
theorem kept_nd {α : Type} (k : Bool) (a : α) (l : List α)
    (hn : l.Nodup) (ha : a ∉ l) : (kept k a l).Nodup := by cases k; exact hn; exact List.nodup_cons.mpr ⟨ha, hn⟩
theorem kept_fin (k : Bool) (a : Sig) (l : List Sig) :
    (kept k a l).toFinset = if k then insert a l.toFinset else l.toFinset := by cases k; rfl; exact List.toFinset_cons ..
private lemma kept_insert_erase (a b : Sig) (U : Finset Sig) :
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
theorem list_run {u} {T : Sig} {k S} (h : Live u T k S) (v : List Sig)
    (hv : v.Nodup) (eqv : v.toFinset = S) : Run u (observe T) k (v.map observe) := by
  classical
  induction h using Live.ind generalizing v with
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
    have bm := kept_nd kb b rest hr br
    have am : a ∉ mid := by
      cases h : kb
      · dsimp only [mid, kept]; rw [h]; exact ar
      · dsimp only [mid, kept]; rw [h]; intro hm; exact (List.mem_cons.mp hm).elim hab ar
    have nd := kept_nd ka a mid bm am
    have ht : tail.toFinset = U := by
      change (kept ka a (kept kb b rest)).toFinset = U
      rw [kept_fin, kept_fin, er]
      exact kept_insert_erase a b U
    have hf : bin d a b ∉ tail := fun hz =>
      fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ht ▸ List.mem_toFinset.mpr hz)))
    have progress := ih (bin d a b :: tail) (List.nodup_cons.mpr ⟨hf, nd⟩) (by rw [List.toFinset_cons, ht])
    change Run _ _ _ ((bin d a b :: kept ka a (kept kb b rest)).map observe) at progress
    rw [List.map_cons, map_kept, map_kept, obs_bin] at progress
    have perm : (a :: b :: rest).Perm v := by
      apply List.perm_of_nodup_nodup_toFinset_eq (List.nodup_cons.mpr ⟨fun hm => (List.mem_cons.mp hm).elim hab ar, List.nodup_cons.mpr ⟨br, hr⟩⟩) hv
      rw [List.toFinset_cons, List.toFinset_cons, er, eqv]
      ext j
      simp only [Finset.mem_insert, Finset.mem_erase]
      exact ⟨fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun h => Or.inr (Or.inr h.2.2))),
             fun h => h.elim (fun ha' => Or.inl ha') (fun h => h.elim (fun hb' => Or.inr (Or.inl hb')) (fun hj => if ha' : j = a then Or.inl ha' else if hb' : j = b then Or.inr (Or.inl hb') else Or.inr (Or.inr ⟨hb', ha', hj⟩)))⟩
    exact Run.perm (perm.map _) (Run.two d hd ka kb progress)
theorem table_inv (f : Wire Row) : table (inv f) = neg (table f) := by
  rw [← table_observe (neg (table f)), obs_neg, observe_table]
theorem table_prime (d : Bool) (f g : Wire Row) : table (combine d f g) = prime d (table f) (table g) := by
  apply bit_ext; intro r; rw [bit_table, bit_prime, bit_table, bit_table]; cases d <;> rfl
theorem available_rep {u} {bank : List (Wire Row)} {a} (h : Available u bank a) :
    Repr u ((bank.map table).map (nrm u)) (table a) := by
  rcases h with hm | ⟨b, rfl⟩ | ⟨rfl, hm⟩
  · exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hm))
  · apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (bit_table _ i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (bit_table _ i).trans (bit_one i).symm)
  · have := table_inv a
    refine Or.inl ?_
    rw [← nrm_neg, ← this]
    exact List.mem_map_of_mem (List.mem_map_of_mem hm)
theorem reach_live_sub {u} {roots : List (Wire Row)} {p bank}
    (h : Reach u roots p bank) {T k S} (run : Live u T k S)
    (sub : ∀ a ∈ S, a ∈ (bank.map table).map (nrm u)) :
    ∃ l V, l ≤ p + k ∧ Live u T l V ∧ ∀ a ∈ V, a ∈ (roots.map table).map (nrm u) := by
  induction h using Reach.ind generalizing k S with
  | start => exact ⟨k, S, by omega, run, sub⟩
  | @two p bank a b d h ha hb ih =>
    rw [List.map_cons, List.map_cons, table_prime] at sub
    have rep := prime_rep d (available_rep ha) (available_rep hb)
    obtain ⟨k', S', hk, run', sub'⟩ := pull_gate (c := 1) run (rep.imp id (fun h => ⟨rfl, h⟩))
      (fun a hm => (List.mem_cons.mp (sub a hm)).elim (fun e => List.mem_append_right _ (List.mem_singleton.mpr e)) (fun hm' => List.mem_append_left _ hm'))
    obtain ⟨l, V, hl, hr, hs⟩ := ih run' sub'
    exact ⟨l, V, by omega, hr, hs⟩
def plainWord (a : Sig) : Bool := !(bit 0 a)
theorem nrm_map {u} {w : List Sig} (h : w.all plainWord = true) : w.map (nrm u) = w := by
  have e : w.map (nrm u) = w.map id := by
    apply List.map_congr_left
    intro a ha
    exact nrm_id (by have hw := List.all_eq_true.mp h a ha; simp only [plainWord, Bool.not_eq_true'] at hw; exact hw)
  rw [e, List.map_id]
theorem reach_live {u} {roots : List Sig} {p bank T} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (h : Reach u (roots.map observe) p bank) (hit : Available u bank (observe T)) :
    ∃ k S, k ≤ p ∧ Live u T k S ∧ ∀ a ∈ S, a ∈ roots := by
  have hm := available_rep hit
  rw [table_observe] at hm
  unfold Repr at hm
  rw [nrm_id (by simp only [plainWord, Bool.not_eq_true'] at nT; exact nT)] at hm
  have mem := hm.resolve_right (fun hn => hn hp)
  obtain ⟨l, V, hl, hr, hs⟩ := reach_live_sub h (Live.stop hp) (fun a ha => by rw [Finset.mem_singleton.mp ha]; exact mem)
  refine ⟨l, V, by omega, hr, ?_⟩
  have e : (roots.map observe).map table = roots := by simp only [List.map_map, Function.comp_def, table_observe, List.map_id']
  rw [e, nrm_map nR] at hs
  exact hs
theorem live_row_difference {u T k S} (h : Live u T k S) {r s : Row}
    (diff : bit r T ≠ bit s T) : ∃ a ∈ S, bit r a ≠ bit s a := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, diff⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hd⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · by_cases aeq : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), ?_⟩
        intro beq
        exact hd (by rw [bit_bin, bit_bin, aeq, beq])
      · exact ⟨a, Finset.mem_insert_self .., aeq⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu), hd⟩
theorem raw_required {u T k S} (h : Live u T k S) (roots : List Sig) (a : Sig)
    (sub : ∀ v ∈ S, v ∈ roots) (r s : Row) (diff : bit r T ≠ bit s T)
    (isolated : ∀ v ∈ roots, v ≠ a → bit r v = bit s v) : a ∈ S := by
  obtain ⟨v, hv, hd⟩ := live_row_difference h diff
  by_cases veq : v = a
  · exact veq ▸ hv
  · exact False.elim (hd (isolated v (sub v hv) veq))
theorem mono_row_difference {u T k S} (h : Live u T k S) (none : u = false) {r s : Row}
    (pos : bit r T = true) (negRow : bit s T = false) : ∃ a ∈ S, bit r a = true ∧ bit s a = false := by
  induction h using Live.ind with
  | stop hp => exact ⟨_, Finset.mem_singleton_self _, pos, negRow⟩
  | @binary k U a b d hd ha hb hab hf _ ih =>
    obtain ⟨v, hv, hp, hn⟩ := ih
    rcases Finset.mem_insert.mp hv with rfl | hu
    · rw [bit_bin] at hp hn
      subst none
      rcases allowed_four hd with rfl | rfl | ⟨h, _⟩ | ⟨h, _⟩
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
def Lower (u : Bool) (roots : List Sig) (T : Sig) (L : Nat) : Prop :=
  ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (observe T) → L ≤ p
def Impossible (u : Bool) (T : Sig) (cap : Nat) (S : Finset Sig) : Prop := ∀ k, k ≤ cap → ¬Live u T k S
def Essential (T : Sig) (roots : List Sig) (a : Sig) : Prop :=
  ∃ r s : Row, bit r T ≠ bit s T ∧ ∀ v ∈ roots, v ≠ a → bit r v = bit s v
theorem lower_impossible {u roots T L} (hp : proper T) (nT : plainWord T = true) (nR : roots.all plainWord = true)
    (essential : ∀ a ∈ roots, Essential T roots a)
    (noRun : Impossible u T L roots.toFinset) : Lower u roots T (L + 1) := by
  intro p bank h ha
  obtain ⟨k, S, hk, run, hs⟩ := reach_live hp nT nR h ha
  have he : roots.toFinset = S := by
    ext a
    rw [List.mem_toFinset]
    refine ⟨fun hm => ?_, hs a⟩
    obtain ⟨r, s, hd, iso⟩ := essential _ hm
    exact raw_required run roots a hs r s hd iso
  by_contra! small
  exact noRun k (by omega) (he.symm ▸ run)
theorem observe_proper {v : Sig} (hv : proper v) : ¬Constant (observe v) := by
  rintro ⟨b, h⟩
  have hr : Repr false [] v := by
    apply repr_const
    cases b
    · exact Or.inl (bit_ext fun i => (congrFun h i).trans (bit_zero i).symm)
    · exact Or.inr (bit_ext fun i => (congrFun h i).trans (bit_one i).symm)
  exact (hr.resolve_left List.not_mem_nil) hv
def W (a : Nat) : Sig := BitVec.ofNat 64 a
def full : Nat := 18446744073709551615
def tbF (w p : Nat) : Bool := Nat.beq (Nat.mod (Nat.div w (Nat.pow 2 p)) 2) 1
theorem tbF_eq (w p : Nat) : tbF w p = w.testBit p := by
  unfold tbF
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.and_comm, Nat.and_one_is_mod]
  show (w / 2 ^ p % 2 == 1) = (w / 2 ^ p % 2 != 0)
  rcases Nat.mod_two_eq_zero_or_one (w / 2 ^ p) with h | h <;> rw [h] <;> rfl
theorem mod2_eq_tb (r : Nat) : Nat.beq (Nat.mod r 2) 1 = r.testBit 0 := by
  change (r % 2 == 1) = r.testBit 0
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> rfl
def tbMask (w m : Nat) : Bool := !(Nat.beq (Nat.land w m) 0)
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
theorem bit_W (r : Row) (a : Nat) : bit r (W a) = a.testBit r.val := by
  unfold bit W; rw [BitVec.getLsbD_ofNat]; simp only [r.isLt, decide_true, Bool.true_and]
theorem tb_land (a b i : Nat) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) := Nat.testBit_and ..
theorem tb_lor (a b i : Nat) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) := Nat.testBit_or ..
theorem tb_xor (a b i : Nat) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) := Nat.testBit_xor ..
theorem nbeq {a b : Nat} (h : a ≠ b) : Nat.beq a b = false := by
  cases e : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true e) h
theorem tbMask_pow2 (w p : Nat) : tbMask w (Nat.pow 2 p) = w.testBit p := by
  unfold tbMask
  cases hw : w.testBit p
  · have hz : Nat.land w (Nat.pow 2 p) = 0 := Nat.eq_of_testBit_eq fun i => by
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, Nat.zero_testBit]
      by_cases hi : p = i
      · subst hi; rw [hw]; rfl
      · simp only [hi, decide_false, Bool.and_false]
    rw [hz]; rfl
  · have hnz : Nat.land w (Nat.pow 2 p) ≠ 0 := by
      intro hz
      have htb := congrArg (fun z => z.testBit p) hz
      rw [tb_land, show Nat.pow 2 p = 2 ^ p from rfl, Nat.testBit_two_pow, decide_eq_true rfl, Bool.and_true, hw, Nat.zero_testBit] at htb
      exact Bool.noConfusion htb
    rw [nbeq hnz]; rfl
theorem W_nb (o a b : Nat) : W (nb o a b) = bin o (W a) (W b) := by
  apply bit_ext; intro r; rw [bit_bin, bit_W, bit_W, bit_W]
  by_cases h0 : o = 0
  · subst h0; exact tb_land a b _
  by_cases h1 : o = 1
  · subst h1; exact tb_lor a b _
  by_cases h2 : o = 2
  · subst h2
    change (Nat.xor a (Nat.land a b)).testBit r.val = _
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
  · unfold nb; rw [nbeq h0, nbeq h1, nbeq h2]; simp only [Bool.cond_false, h0, h1, h2, ite_false]
    rw [tb_xor, tb_land]; cases a.testBit r.val <;> cases b.testBit r.val <;> rfl
theorem bin_four (u : Bool) (o : Nat) (h : (u || Nat.blt o 2) = true) : ∃ e, allowed u e ∧ ∀ a b, bin o a b = bin e a b := by
  cases u
  · refine ⟨o, Or.inl ?_, fun _ _ => rfl⟩; simpa only [Bool.false_or, Nat.blt_eq] using h
  · by_cases h : o < 4
    · exact ⟨o, Or.inr ⟨rfl, h⟩, fun _ _ => rfl⟩
    · refine ⟨3, Or.inr ⟨rfl, by omega⟩, fun a b => ?_⟩
      have h0 : o ≠ 0 := by omega
      have h1 : o ≠ 1 := by omega
      have h2 : o ≠ 2 := by omega
      simp only [bin, h0, h1, h2, Nat.reduceEqDiff, ite_false]
theorem W_full : W full = one := by
  apply bit_ext; intro r; rw [bit_W, bit_one]; revert r; decide +kernel
theorem W_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : W a = W b) : a = b := by
  have := congrArg BitVec.toNat h
  simpa only [W, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using this
def rootsW (R : List Nat) : List Sig := R.map fun i => W (xN i)
def LowN (u : Bool) (R : List Nat) (T L : Nat) : Prop := Lower u (rootsW R) (W T) L
def baseOK (T : Nat) (R : List Nat) (E : List (Nat × Nat × Nat)) : Bool :=
  decide (T < 2 ^ 64) && !(T.testBit 0) && (E.map Prod.fst == R) && !R.isEmpty && decide (rootsW R).Nodup &&
  R.all (fun i => !((xN i).testBit 0)) &&
  E.all (fun e => decide (e.2.1 < 64) && decide (e.2.2 < 64) && (T.testBit e.2.1 != T.testBit e.2.2) &&
    R.all (fun i => i == e.1 || (xN i).testBit e.2.1 == (xN i).testBit e.2.2))
abbrev BaseP (T : Nat) (R : List Nat) : Prop :=
  T < 2 ^ 64 ∧ plainWord (W T) = true ∧ (rootsW R).Nodup ∧ (rootsW R).all plainWord = true ∧
  (∀ a ∈ rootsW R, Essential (W T) (rootsW R) a) ∧ proper (W T)
theorem baseOK_ok {T R E} (h : baseOK T R E = true) : BaseP T R := by
  simp only [baseOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true', List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨hT, h0⟩, hE⟩, hne⟩, nd⟩, pr⟩, he⟩ := h
  have ess : ∀ a ∈ rootsW R, Essential (W T) (rootsW R) a := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [← hE] at hi
    obtain ⟨e, hem, rfl⟩ := List.mem_map.mp hi
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := he e hem
    refine ⟨⟨e.2.1, h1⟩, ⟨e.2.2, h2⟩, ?_, ?_⟩
    · rw [bit_W, bit_W]; intro eq; simp only [eq, bne_self_eq_false, Bool.false_eq_true] at h3
    · intro v hv hne
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
      rw [bit_W, bit_W]
      have := h4 j hj
      simp only [Bool.or_eq_true, beq_iff_eq] at this
      rcases this with rfl | this
      · exact absurd rfl hne
      · exact this
  refine ⟨hT, ?_, nd, ?_, ess, ?_⟩
  · have : bit 0 (W T) = false := (bit_W 0 T).trans h0; simp only [plainWord, this, Bool.not_false]
  · rw [List.all_eq_true]; intro a ha; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have : bit 0 (W (xN i)) = false := (bit_W 0 _).trans (by have hp := pr i hi; cases he : (xN i).testBit 0; exact he; rw [he] at hp; exact Bool.noConfusion hp)
    simp only [plainWord, this, Bool.not_false]
  · cases R with
    | nil => exact False.elim (Bool.noConfusion hne)
    | cons i R =>
      obtain ⟨r, s, hd, _⟩ := ess (W (xN i)) (List.mem_map_of_mem (List.mem_cons_self ..))
      constructor
      · intro hh; rw [hh, bit_zero, bit_zero] at hd; exact hd rfl
      · intro hh; rw [hh, bit_one, bit_one] at hd; exact hd rfl
theorem lowOf {u T R E K} (hB : baseOK T R E = true) (h : Impossible u (W T) K (rootsW R).toFinset) :
    LowN u R T (K + 1) := by
  have b := baseOK_ok hB
  exact lower_impossible b.2.2.2.2.2 b.2.1 b.2.2.2.1 b.2.2.2.2.1 h
theorem xN_tb : ∀ (i : Fin 6) (q : Fin 64), (xN i.val).testBit q.val = q.val.testBit i.val := by
  intro i; fin_cases i <;> decide +kernel
def childTwo (ws : List Sig) (a b : Sig) (d : Nat) (ka kb : Bool) : List Sig :=
  bin d a b :: kept ka a (kept kb b ((ws.erase a).erase b))
theorem erase_fin {l : List Sig} (h : l.Nodup) (a : Sig) : (l.erase a).toFinset = l.toFinset.erase a := by
  ext x; simp only [List.mem_toFinset, h.mem_erase_iff, Finset.mem_erase]
theorem enum_step {u} {T : Sig} {cap : Nat} {ws : List Sig} (hn : ws.Nodup) (out : T ∉ ws)
    (twoStep : ∀ a ∈ ws, ∀ b ∈ ws, ∀ d, allowed u d → ∀ ka kb, a ≠ b → bin d a b ∉ ws →
      proper (bin d a b) → (childTwo ws a b d ka kb).length ≤ cap →
      Impossible u T (cap - 1) (childTwo ws a b d ka kb).toFinset) :
    Impossible u T cap ws.toFinset := by
  classical
  intro k hk h
  generalize he : ws.toFinset = S at h
  induction h using Live.ind with
  | stop hp => exact out (List.mem_toFinset.mp (he.symm ▸ Finset.mem_singleton_self _))
  | @binary k U a b d hd ha hb hab hf tail _ =>
    have am : a ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_self _ _)
    have bm : b ∈ ws := List.mem_toFinset.mp (he.symm ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    have fresh : bin d a b ∉ ws := fun h => hf (he ▸ List.mem_toFinset.mpr h)
    have hz := live_proper tail _ (Finset.mem_insert_self _ _)
    let ka := decide (a ∈ U)
    let kb := decide (b ∈ U)
    let rest := (ws.erase a).erase b
    have er : rest.toFinset = (ws.toFinset.erase a).erase b := by
      rw [show rest = (ws.erase a).erase b by rfl, erase_fin (hn.erase _) b, erase_fin hn a]
    have her : ((insert a (insert b U)).erase a).erase b = (U.erase a).erase b := by
      ext j; simp only [Finset.mem_erase, Finset.mem_insert]
      exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
             fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
    have ke : (kept ka a (kept kb b rest)).toFinset = U := by
      rw [kept_fin, kept_fin, er, he, her]
      exact kept_insert_erase a b U
    have rn : rest.Nodup := (hn.erase _).erase _
    have ar : a ∉ rest := fun h => (hn.not_mem_erase) (List.mem_of_mem_erase h)
    have br : b ∉ rest := (hn.erase a).not_mem_erase
    have nk := kept_nd kb b rest rn br
    have ax : a ∉ kept kb b rest := by cases hkb : kb; exact ar; simp only [kept, ite_true, List.mem_cons, not_or]; exact ⟨hab, ar⟩
    have nd : (childTwo ws a b d ka kb).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka a _ nk ax⟩
      intro h; exact hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (ke ▸ List.mem_toFinset.mpr h)))
    have eq : (childTwo ws a b d ka kb).toFinset = insert (bin d a b) U := by
      change (bin d a b :: kept ka a (kept kb b rest)).toFinset = _; rw [List.toFinset_cons, ke]
    have sc := live_size tail
    have len : (childTwo ws a b d ka kb).length ≤ cap := by rw [← List.toFinset_card_of_nodup nd, eq]; omega
    exact twoStep a am b bm d hd ka kb hab fresh hz len k (by omega) (eq.symm ▸ tail)
def opOK (u : Bool) (o : Nat) : Bool := u || Nat.blt o 2
def bl (b : Bool) : Nat := bif b then 1 else 0
def kidW (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Sig := W z :: kept ka (W a) (kept kb (W b) (rest.map W))
def mem1 (z : Nat) (l : List Nat) : Bool := l.any fun x => Nat.beq x z
def kidRaw (rest : List Nat) (a b z : Nat) (ka kb : Bool) : List Nat :=
  z :: (bif ka then a :: (bif kb then b :: rest else rest) else bif kb then b :: rest else rest)
theorem kidRaw_fin (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidRaw rest a b z ka kb).map W).toFinset = (kidW rest a b z ka kb).toFinset := by
  ext v; cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, List.mem_map]
theorem kidRaw_len (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    (kidRaw rest a b z ka kb).length = (kidW rest a b z ka kb).length := by
  cases ka <;> cases kb <;> simp only [kidRaw, kidW, kept, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map]
theorem mem_kidRaw {rest : List Nat} {a b z x : Nat} {ka kb : Bool} (hx : x ∈ kidRaw rest a b z ka kb) :
    x = z ∨ (ka = true ∧ x = a) ∨ (kb = true ∧ x = b) ∨ x ∈ rest := by
  cases ka <;> cases kb <;> simp only [kidRaw, Bool.cond_false, Bool.cond_true, List.mem_cons] at hx
  · exact hx.elim (fun h => Or.inl h) (fun h => Or.inr (Or.inr (Or.inr h)))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => Or.inr (Or.inr (Or.inr h))))
  · exact hx.elim (fun h => Or.inl h) (fun h => h.elim (fun h => Or.inr (Or.inl ⟨rfl, h⟩)) (fun h => h.elim (fun h => Or.inr (Or.inr (Or.inl ⟨rfl, h⟩))) (fun h => Or.inr (Or.inr (Or.inr h)))))
theorem kidRaw_nd {rest : List Nat} {a b z : Nat} {ka kb : Bool} (nk : (kidW rest a b z ka kb).Nodup) :
    ((kidRaw rest a b z ka kb).map W).Nodup := by
  apply List.dedup_eq_self.mp; apply (List.dedup_sublist _).eq_of_length
  have c1 : ((kidRaw rest a b z ka kb).map W).toFinset.card = (kidW rest a b z ka kb).length := by
    rw [kidRaw_fin, List.toFinset_card_of_nodup nk]
  rw [List.card_toFinset] at c1; rw [c1, List.length_map, kidRaw_len]
def nth : List α → Nat → Option α
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => nth xs n
theorem nth_mem : ∀ {l : List α} {n : Nat} {x : α}, nth l n = some x → x ∈ l
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self ..
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (nth_mem h)
def asc : List Nat → Bool
  | [] => true
  | [x] => Nat.blt x (2 ^ 64)
  | x :: y :: l => Nat.blt x y && asc (y :: l)
theorem asc_ok {l : List Nat} (h : asc l = true) : l.Pairwise (· < ·) ∧ ∀ x ∈ l, x < 2 ^ 64 := by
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
theorem asc_nodup {l : List Nat} (h : asc l = true) : l.Nodup ∧ (l.map W).Nodup := by
  obtain ⟨h1, h2⟩ := asc_ok h
  have nd : l.Nodup := h1.imp (fun h => Nat.ne_of_lt h)
  refine ⟨nd, nd.map_on fun x hx y hy e => W_inj (h2 x hx) (h2 y hy) e⟩
def LevelN (u : Bool) (T k : Nat) (Ws : List (List Nat)) : Prop :=
  ∀ s ∈ Ws, Impossible u (W T) k (s.map W).toFinset
theorem LevelN_nil (u T k) : LevelN u T k [] := fun _ h => by cases h
private lemma not_skip_of {z : Nat} {s : List Nat} (hnot0 : W z ≠ zero) (hnot1 : W z ≠ one) (hfresh : W z ∉ s.map W) :
    (Nat.beq z 0 || Nat.beq z full || mem1 z s) = false := by
  cases h : Nat.beq z 0 || Nat.beq z full || mem1 z s
  · rfl
  · simp only [Bool.or_eq_true] at h
    rcases h with (hz0 | hzf) | hzs
    · exact False.elim (hnot0 (by rw [Nat.eq_of_beq_eq_true hz0]; rfl))
    · exact False.elim (hnot1 (by rw [Nat.eq_of_beq_eq_true hzf]; exact W_full))
    · obtain ⟨y, hy, e⟩ := List.any_eq_true.mp hzs
      exact False.elim (hfresh (by rw [← Nat.eq_of_beq_eq_true e]; exact List.mem_map_of_mem hy))
theorem lowSearch {u R T E K W'} (hB : baseOK T R E = true) (hI : LevelN u T K W')
    (h : W'.contains (R.map xN) = true) : LowN u R T (K + 1) := by
  apply lowOf hB
  simp only [List.contains_eq_mem, decide_eq_true_eq] at h
  have := hI (R.map xN) h
  simpa only [rootsW, List.map_map, Function.comp_def] using this
def restrictRows {R S : Type} (rows : S → R) (a : Wire R) : Wire S := fun r => a (rows r)
theorem restrict_kept {R S : Type} (rows : S → R) (k : Bool) (a : Wire R) (ws) :
    (kept k a ws).map (restrictRows rows) = kept k (restrictRows rows a) (ws.map (restrictRows rows)) := by cases k <;> rfl
theorem restrict_comb {R S : Type} (rows : S → R) (d) (a b : Wire R) :
    restrictRows rows (comb d a b) = comb d (restrictRows rows a) (restrictRows rows b) := by unfold comb; split_ifs <;> rfl
theorem restrict_run {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws) :
    Run u (restrictRows rows goal) s (ws.map (restrictRows rows)) := by
  induction h using Run.ind with
  | stop => exact Run.stop
  | perm p _ ih => exact Run.perm (p.map _) ih
  | two op hd ka kb _ ih => simp only [List.map_cons, restrict_kept, restrict_comb] at ih ⊢; exact Run.two op hd ka kb ih
theorem projected_bound {R S : Type} {u} (rows : S → R) {goal s ws} (h : Run u goal s ws)
    (nc : ¬Constant (restrictRows rows goal)) {roots : List (Wire S)} {p bank L}
    (hp : Reach u roots p bank) (hs : supply u bank (ws.map (restrictRows rows)))
    (hl : ∀ q bs, Reach u roots q bs → Available u bs (restrictRows rows goal) → L ≤ q) :
    L + mass (ws.map (restrictRows rows)) ≤ p + s := by
  obtain ⟨q, bs, hq, ht, hle⟩ := contraction nc (restrict_run rows h) roots hp hs
  have hqle := hl q bs hq ht
  omega
abbrev SliceD := Nat × Nat × List Nat × Bool
def SliceProp (u : Bool) (R : List Nat) (T : Nat) (s : SliceD) : Prop :=
  (∃ (f : Row → Row) (roots : List Sig), (∀ r, bit (f r) (W s.1) = true) ∧
    (∀ a ∈ rootsW R, Available u (roots.map observe) (restrictRows f (observe a))) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → s.2.1 ≤ p) ∧
  ∀ v ∈ s.2.2.1, v ∈ R
def nodupB : List Nat → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && nodupB xs
theorem nodupB_ok {l : List Nat} (h : nodupB l = true) : l.Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [nodupB, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at h
    exact List.nodup_cons.mpr ⟨h.1, ih h.2⟩
def rowOf : List Nat → Nat → Nat → Nat
  | [], w, _ => w
  | v :: vs, w, r => rowOf vs (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 then Nat.pow 2 v else 0)) (r / 2)
theorem tb_bit_add (v i : Nat) (b : Bool) :
    (if b = true then Nat.pow 2 v else 0 : Nat).testBit i = (b && decide (i = v)) := by
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_testBit, Bool.false_and]
  · simp only [↓reduceIte, Bool.true_and, show Nat.pow 2 v = 2 ^ v from rfl]
    by_cases h : i = v
    · subst h; rw [Nat.testBit_two_pow_self, decide_eq_true rfl]
    · rw [Nat.testBit_two_pow, decide_eq_false (Ne.symm h), decide_eq_false h]
theorem rowOf_lt (vs : List Nat) (w r : Nat) (hw : w < 64) (hv : ∀ v ∈ vs, v < 6) :
    rowOf vs w r < 64 := by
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
theorem rowOf_tb_not_mem (vs : List Nat) (w r i : Nat) (hi : i ∉ vs) :
    (rowOf vs w r).testBit i = w.testBit i := by
  induction vs generalizing w r with
  | nil => rfl
  | cons v vs ih =>
    have hne : i ≠ v := fun h => hi (h ▸ List.mem_cons_self ..)
    have hni : i ∉ vs := fun h => hi (List.mem_cons_of_mem v h)
    rw [rowOf, ih _ _ hni, tb_lor, tb_bit_add, decide_eq_false hne, Bool.and_false, Bool.or_false]
theorem rowOf_tb_get (vs : List Nat) (w r j : Nat) (hj : j < vs.length) (nd : vs.Nodup)
    (hw : ∀ v ∈ vs, w.testBit v = false) :
    (rowOf vs w r).testBit vs[j] = r.testBit j := by
  induction vs generalizing w r j with
  | nil => exact absurd hj (Nat.not_lt_zero _)
  | cons v vs ih =>
    obtain ⟨hv_not, nd_vs⟩ := List.nodup_cons.mp nd
    cases j with
    | zero =>
      simp only [rowOf, List.getElem_cons_zero]
      rw [rowOf_tb_not_mem vs _ _ v hv_not, tb_lor, tb_bit_add, hw v (List.mem_cons_self ..), mod2_eq_tb, decide_eq_true rfl, Bool.and_true, Bool.false_or]
    | succ j =>
      simp only [rowOf, List.getElem_cons_succ]
      have hj' : j < vs.length := by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj
      have hw' : ∀ x ∈ vs, (Nat.lor w (if Nat.beq (Nat.mod r 2) 1 = true then Nat.pow 2 v else 0)).testBit x = false := by
        intro x hx
        have hxv : x ≠ v := fun h => hv_not (h ▸ hx)
        rw [tb_lor, tb_bit_add, hw x (List.mem_cons_of_mem v hx), decide_eq_false hxv, Bool.and_false, Bool.or_false]
      rw [ih _ (r / 2) j hj' nd_vs hw', ← Nat.pow_one 2, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.add_comm 1 j]
def sliceChk (u : Bool) (R : List Nat) (T : Nat) (R' : List Nat) (G d : Nat) (vs : List Nat) (w : Nat) (flip : Bool) : Bool :=
  (!flip || u) &&
  Nat.blt w 64 &&
  R.all (fun i => Nat.blt i 6) &&
  vs.all (fun v => R.contains v && !(tbF w v)) &&
  nodupB vs &&
  (List.range vs.length).all (fun j => Nat.blt j 6 && R'.contains j) &&
  (List.range 64).all (fun r => let q := rowOf vs w r; tbF d q && ((tbF T q ^^ flip) == tbF G r))
theorem mkSlice {u R T E R' E' G d L vs w flip} (_hB : baseOK T R E = true) (hB' : baseOK G R' E' = true)
    (hL : LowN u R' G L) (h : sliceChk u R T R' G d vs w flip = true) : SliceProp u R T (d, L, vs, flip) := by
  have b' := baseOK_ok hB'
  simp only [sliceChk, tbF_eq, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    Bool.not_eq_true', Nat.blt_eq, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hfu, hw64⟩, hR6⟩, hvs⟩, hnd⟩, hR'⟩, hr⟩ := h
  have hv6 : ∀ v ∈ vs, v < 6 := fun v hv' => hR6 v (hvs v hv').1
  have nd_vs : vs.Nodup := nodupB_ok hnd
  let f : Row → Row := fun r => ⟨rowOf vs w r.val, rowOf_lt vs w r.val hw64 hv6⟩
  have fe (r : Row) (a : Nat) : bit (f r) (W a) = a.testBit (f r).val := bit_W _ _
  have hdom : ∀ r, bit (f r) (W d) = true := fun r => (fe r d).trans (hr r.val r.isLt).1
  have hav : ∀ a ∈ rootsW R, Available u ((rootsW R').map observe) (restrictRows f (observe a)) := by
    intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi6 : i < 6 := hR6 i hi
    by_cases hiv : i ∈ vs
    · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hiv
      obtain ⟨hj6, hjR'⟩ := hR' j hj
      have e : restrictRows f (observe (W (xN vs[j]))) = observe (W (xN j)) := by
        funext r
        change bit (f r) (W (xN vs[j])) = bit r (W (xN j))
        rw [fe, bit_W, xN_tb ⟨vs[j], hi6⟩ (f r), xN_tb ⟨j, hj6⟩ r]
        exact rowOf_tb_get vs w r.val j hj nd_vs (fun x hx => (hvs x hx).2)
      rw [e]; exact Or.inl (List.mem_map_of_mem (List.mem_map_of_mem hjR'))
    · have e : restrictRows f (observe (W (xN i))) = fun _ => w.testBit i := by
        funext r
        change bit (f r) (W (xN i)) = w.testBit i
        rw [fe, xN_tb ⟨i, hi6⟩ (f r)]
        exact rowOf_tb_not_mem vs w r.val i hiv
      exact Or.inr (Or.inl ⟨w.testBit i, e⟩)
  refine ⟨⟨f, rootsW R', hdom, hav, ?_, ?_⟩, fun v hv' => (hvs v hv').1⟩
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact observe_proper b'.2.2.2.2.2
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      rw [obs]; exact fun hc => observe_proper b'.2.2.2.2.2 (by rw [← inv_inv' (observe (W G))]; exact inv_constant hc)
  · cases flip
    · have obs : restrictRows f (observe (W T)) = observe (W G) := by
        funext r; change bit (f r) (W T) = bit r (W G); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_false] at hq; exact hq
      rw [obs]; exact hL
    · have hu : u = true := hfu.resolve_left (fun hh => Bool.noConfusion hh)
      have obs : restrictRows f (observe (W T)) = inv (observe (W G)) := by
        funext r; change bit (f r) (W T) = !(bit r (W G)); rw [fe, bit_W]
        have hq := (hr r.val r.isLt).2; simp only [Bool.xor_true] at hq
        rw [← hq, Bool.not_not]
      intro p bank hrp ha
      rw [obs] at ha
      have ha' := avail_inv hu ha
      rw [inv_inv'] at ha'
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
def mkPool (u : Bool) (P : List Nat) : List (Nat × Nat × Nat) → List Nat
  | [] => P
  | c :: cs => mkPool u (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) cs
def initPool (d : Nat) (vs : List Nat) : List Nat := vs.map fun v => Nat.land (xN v) d
abbrev RF (f : Row → Row) (v : Nat) : Wire Row := restrictRows f (observe (W v))
def PS (u : Bool) (f : Row → Row) (bank : List (Wire Row)) (P : List Nat) : Prop := ∀ v ∈ P, Available u bank (RF f v)
theorem rf_apply (f : Row → Row) (v : Nat) (r : Row) : RF f v r = v.testBit (f r).val := bit_W _ _
theorem rf_land {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : RF f (Nat.land v d) = RF f v := by
  funext r; have h := dom r; rw [bit_W] at h; rw [rf_apply, rf_apply]
  have : (Nat.land v d).testBit (f r).val = (v.testBit (f r).val && d.testBit (f r).val) := Nat.testBit_and ..
  rw [this, h, Bool.and_true]
theorem rf_zero {f : Row → Row} : RF f 0 = fun _ => false := by funext r; rw [rf_apply]; exact Nat.zero_testBit _
theorem rf_dom {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) : RF f d = fun _ => true := by funext r; exact dom r
theorem rf_xor {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (m : Nat) : RF f (Nat.xor d m) = inv (RF f m) := by
  funext r; have h := dom r; rw [bit_W] at h; change RF f (Nat.xor d m) r = !(RF f m r); rw [rf_apply, rf_apply]
  have : (Nat.xor d m).testBit (f r).val = ((d.testBit (f r).val) ^^ (m.testBit (f r).val)) := Nat.testBit_xor ..
  rw [this, h, Bool.true_xor]
theorem cn_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (v : Nat) : cn d v ≤ cost (RF f v) := by
  change (bif (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d) then 1 else 0) ≤ _
  cases h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d)
  · exact Nat.zero_le _
  · have c : Constant (RF f v) := by
      rw [← rf_land dom v]; rw [Bool.or_eq_true] at h
      rcases h with h | h
      · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact ⟨false, rfl⟩
      · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact ⟨true, rfl⟩
    simp only [cost, c, ↓reduceIte]; exact Nat.le_refl 1
theorem av_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P v} (hP : PS u f bank P)
    (h : av u d P v = true) : Available u bank (RF f v) := by
  simp only [av, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
  rw [← rf_land dom v]
  rcases h with (h | h) | ⟨x, hx, h | ⟨hu, h⟩⟩
  · rw [Nat.eq_of_beq_eq_true h, rf_zero]; exact Or.inr (Or.inl ⟨false, rfl⟩)
  · rw [Nat.eq_of_beq_eq_true h, rf_dom dom]; exact Or.inr (Or.inl ⟨true, rfl⟩)
  · rw [← Nat.eq_of_beq_eq_true h]; exact hP x hx
  · have e := hP x hx; rw [Nat.eq_of_beq_eq_true h, rf_xor dom] at e
    have e' := avail_inv hu e; rwa [inv_inv'] at e'
theorem pay_nb {u} {f : Row → Row} {roots bank p P} (o a b : Nat) (ho : opOK u o = true) (hr : Reach u roots p bank) (hP : PS u f bank P)
    (ha : Available u bank (RF f a)) (hb : Available u bank (RF f b)) :
    ∃ next, Reach u roots (p + 1) next ∧ PS u f next P ∧ Available u next (RF f (nb o a b)) ∧ ∀ v, Available u bank v → Available u next v := by
  obtain ⟨e, he, heq⟩ := bin_four u o ho
  have hn : RF f (nb o a b) = comb e (RF f a) (RF f b) := by unfold RF; rw [W_nb, heq, obs_bin, restrict_comb]
  obtain ⟨op, x, y, e1, hx, hy, _, _⟩ := comb_prime (d := e) he ha hb
  refine ⟨_, Reach.two op hr hx hy, fun v hv => available_cons _ (hP v hv), ?_, fun v hv => available_cons _ hv⟩
  rw [hn, e1]; exact Or.inl (List.mem_cons_self ..)
theorem getD_ps {u} {f : Row → Row} {bank P} (hP : PS u f bank P) (i : Nat) : Available u bank (RF f (P.getD i 0)) := by
  rw [List.getD_eq_getElem?_getD]
  cases h : P[i]? with
  | none => exact Or.inr (Or.inl ⟨false, rf_zero⟩)
  | some a => exact hP a (List.mem_of_getElem? h)
theorem mkPool_ok {u} {f : Row → Row} {roots} (cs : List (Nat × Nat × Nat)) {bank p P} (hr : Reach u roots p bank)
    (hP : PS u f bank P) : ∃ next, Reach u roots (p + cs.length) next ∧ PS u f next (mkPool u P cs) := by
  induction cs generalizing bank p P with
  | nil => exact ⟨bank, hr, hP⟩
  | cons c cs ih =>
    have big : ∃ next, Reach u roots (p + 1) next ∧ PS u f next (bif opOK u c.1 then P ++ [nb c.1 (P.getD c.2.1 0) (P.getD c.2.2 0)] else P) := by
      cases ho : opOK u c.1
      · refine ⟨_, Reach.two false hr (Or.inr (Or.inl ⟨false, rfl⟩)) (Or.inr (Or.inl ⟨false, rfl⟩)), fun v hv => available_cons _ (hP v hv)⟩
      · obtain ⟨next, h1, h2, h3, _⟩ := pay_nb c.1 _ _ ho hr hP (getD_ps hP c.2.1) (getD_ps hP c.2.2)
        refine ⟨next, h1, fun v hv => ?_⟩
        rw [Bool.cond_true] at hv
        rcases List.mem_append.mp hv with hv | hv
        · exact h2 v hv
        · rw [List.mem_singleton.mp hv]; exact h3
    obtain ⟨next, h1, this⟩ := big
    obtain ⟨out, o1, o2⟩ := ih h1 this
    exact ⟨out, by rw [List.length_cons, show p + (cs.length + 1) = p + 1 + cs.length by omega]; exact o1, o2⟩
abbrev CutV := Nat × Nat × Nat × List Nat
def avD (u : Bool) (d : Nat) (P : List Nat) (m : Nat) : Bool :=
  let dm := Nat.xor d m
  P.any (fun x => Nat.beq x m || (u && Nat.beq x dm))
def cutRest (u : Bool) (d : Nat) (P : List Nat) : List Nat → Nat → Option Nat
  | [], acc => some acc
  | v :: vs, acc =>
    let m := Nat.land v d
    if Nat.beq m 0 || Nat.beq m d then cutRest u d P vs (Nat.add acc 1)
    else if avD u d P m then cutRest u d P vs acc
    else none
def keepC (d : Nat) (ka : Bool) (a : Nat) : Nat := bif ka then cn d a else 0
def cutEval (u : Bool) (k : Nat) (rest : List Nat) (a b z : Nat) (ka kb : Bool) (c : CutV) : Bool :=
  match cutRest u c.1 c.2.2.2 rest 0 with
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
theorem avD_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) {v}
    (h : (Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d || avD u d P (Nat.land v d)) = true) :
    Available u bank (RF f v) :=
  av_ok dom hP (by simpa only [av, avD] using h)
theorem cutRest_ok {u} {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) {bank P} (hP : PS u f bank P) :
    ∀ (l : List Nat) (acc s0 : Nat), cutRest u d P l acc = some s0 →
      (∀ v ∈ l, Available u bank (RF f v)) ∧ acc + sumc d l = s0
  | [], acc, s0, h => by
    simp only [cutRest, Option.some.injEq] at h
    exact ⟨fun _ hv => (by cases hv), by rw [sumc, Nat.add_zero]; exact h⟩
  | v :: vs, acc, s0, h => by
    unfold cutRest at h; dsimp only at h
    cases hc : Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h
      cases ha : avD u d P (Nat.land v d)
      · simp only [ha, Bool.false_eq_true, ↓reduceIte] at h; cases h
      · simp only [ha, ↓reduceIte] at h
        obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs acc s0 h
        refine ⟨fun x hx => ?_, ?_⟩
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact avD_ok dom hP (by rw [ha, Bool.or_true])
          · exact ih1 x hx
        · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
          rw [hc]; simp only [Bool.cond_false, Nat.add_eq, Nat.zero_add]; exact ih2
    · simp only [hc, ↓reduceIte] at h
      obtain ⟨ih1, ih2⟩ := cutRest_ok dom hP vs (Nat.add acc 1) s0 h
      refine ⟨fun x hx => ?_, ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact avD_ok dom hP (by rw [hc, Bool.true_or])
        · exact ih1 x hx
      · change acc + (Nat.add (bif Nat.beq (Nat.land v d) 0 || Nat.beq (Nat.land v d) d then 1 else 0) (sumc d vs)) = s0
        rw [hc]
        simp only [Bool.cond_true, Nat.add_eq] at ih2 ⊢
        omega
theorem sumc_ok {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (l : List Nat) :
    sumc d l ≤ mass (l.map (RF f)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons v l ih => rw [List.map_cons, mass_cons]; exact Nat.add_le_add (cn_ok dom v) ih
theorem mass_keep {f : Row → Row} {d : Nat} (dom : ∀ r, bit (f r) (W d) = true) (ka : Bool) (a : Nat) (l : List (Wire Row)) :
    keepC d ka a + mass l ≤ mass (kept ka (RF f a) l) := by
  cases ka
  · simp only [keepC, kept, Bool.cond_false, Bool.false_eq_true, ite_false, Nat.zero_add, Nat.le_refl]
  · exact Nat.add_le_add_right (cn_ok dom a) _
theorem kid_map (f : Row → Row) (rest : List Nat) (a b z : Nat) (ka kb : Bool) :
    ((kidW rest a b z ka kb).map observe).map (restrictRows f) =
      RF f z :: kept ka (RF f a) (kept kb (RF f b) (rest.map (RF f))) := by
  cases ka <;> cases kb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_map, Function.comp_def, RF]
def CutP (u : Bool) (_R : List Nat) (T : Nat) (c : CutV) : Prop :=
  ∃ (f : Row → Row) (roots : List Sig) (bank : List (Wire Row)), (∀ r, bit (f r) (W c.1) = true) ∧
    ¬Constant (restrictRows f (observe (W T))) ∧ Reach u (roots.map observe) c.2.2.1 bank ∧ PS u f bank c.2.2.2 ∧
    ∀ p bank, Reach u (roots.map observe) p bank → Available u bank (restrictRows f (observe (W T))) → c.2.1 ≤ p
theorem cut_sound {u R T c k rest a b o ka kb} (hc : CutP u R T c) (ho : opOK u o = true)
    (nd : (kidW rest a b (nb o a b) ka kb).Nodup)
    (h : cutEval u k rest a b (nb o a b) ka kb c = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ka kb).toFinset := by
  obtain ⟨f, roots, bank, dom, nc, hr, hP, lo⟩ := hc
  unfold cutEval at h
  cases hr0 : cutRest u c.1 c.2.2.2 rest 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h; dsimp only at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP rest 0 s0 hr0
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
        (sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b) := by
      have e1 : (bif cz then 1 else 0) = cn c.1 (nb o a b) := rfl
      have e2 : (bif ka && ca then 1 else 0) = keepC c.1 ka a := by cases ka <;> rfl
      have e3 : (bif kb && cb then 1 else 0) = keepC c.1 kb b := by cases kb <;> rfl
      rw [← hs0, e1, e2, e3]; omega
    have key : ∃ q bank', Reach u (roots.map observe) q bank' ∧ PS u f bank' c.2.2.2 ∧ Available u bank' (RF f (nb o a b)) ∧
        (∀ v, Available u bank v → Available u bank' v) ∧
        k + q < c.2.1 + ((sumc c.1 rest + cn c.1 (nb o a b)) + (keepC c.1 ka a + keepC c.1 kb b)) := by
      cases hz : cz || avD u c.1 c.2.2.2 mz
      · simp only [hz, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, Nat.blt_eq] at h
        obtain ⟨⟨ha', hb'⟩, hlt⟩ := h
        obtain ⟨next, n1, n2, n3, n4⟩ := pay_nb o a b ho hr hP (avD_ok dom hP ha') (avD_ok dom hP hb')
        refine ⟨_, next, n1, n2, n3, n4, ?_⟩
        simp only [Nat.add_eq] at hlt
        rw [hsum] at hlt
        exact hlt
      · simp only [hz, ↓reduceIte, Nat.blt_eq] at h
        refine ⟨_, bank, hr, hP, avD_ok dom hP hz, fun _ h => h, ?_⟩
        simp only [Nat.add_eq] at h
        rw [hsum] at h
        exact h
    obtain ⟨q, bank', r1, r2, r3, hadv, r4⟩ := key
    intro k' hk run
    have supp : supply u bank' (((kidW rest a b (nb o a b) ka kb).map observe).map (restrictRows f)) := by
      rw [kid_map]
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact r3
      have kb' : ∀ v ∈ kept kb (RF f b) (rest.map (RF f)), Available u bank' v := by
        intro v hv
        cases kb
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
        · rcases List.mem_cons.mp hv with rfl | hv
          · exact avD_ok dom r2 (hkb rfl)
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv; exact hadv _ (h1 x hx)
      cases ka
      · exact kb' v hv
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact avD_ok dom r2 (hka rfl)
        · exact kb' v hv
    have bound := projected_bound f (list_run run _ nd rfl) nc r1 supp lo
    rw [kid_map, mass_cons] at bound
    have m1 := mass_keep dom ka a (kept kb (RF f b) (rest.map (RF f)))
    have m2 := mass_keep dom kb b (rest.map (RF f))
    have m3 := sumc_ok dom rest
    have m4 := cn_ok dom (nb o a b)
    omega
def mkCut (u : Bool) (Z : List SliceD) (c : Nat × List (Nat × Nat × Nat)) : CutV :=
  let s := Z.getD c.1 (0, 0, [], false)
  (s.1, s.2.1, c.2.length, mkPool u (initPool s.1 s.2.2.1) c.2)
theorem cutsGood {u R T} {Z : List SliceD} {C : List (Nat × List (Nat × Nat × Nat))} (hZ : ∀ s ∈ Z, SliceProp u R T s)
    (hC : C.all (fun c => Nat.blt c.1 Z.length) = true) : ∀ c ∈ C.map (mkCut u Z), CutP u R T c := by
  intro c hc
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hc
  have hi : q.1 < Z.length := by simpa only [Nat.blt_eq] using List.all_eq_true.mp hC q hq
  have hm : Z.getD q.1 (0, 0, [], false) ∈ Z := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  obtain ⟨⟨f, roots, dom, base, nc, lo⟩, hv⟩ := hZ _ hm
  have ps : PS u f (roots.map observe) (initPool (Z.getD q.1 (0, 0, [], false)).1 (Z.getD q.1 (0, 0, [], false)).2.2.1) := by
    intro v hv'
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv'
    rw [rf_land dom]
    exact base _ (List.mem_map_of_mem (hv j hj))
  obtain ⟨bank, b1, b2⟩ := mkPool_ok q.2 (Reach.start (u := u) (roots := roots.map observe)) ps
  exact ⟨f, roots, bank, dom, nc, by simpa only [mkCut, Nat.zero_add] using b1, b2, lo⟩
def permN (_l : List Nat) (v : Nat) : Nat := v
theorem permN_inj : ∀ (l : List Nat) (_hl : ∀ i ∈ l, i < 5) {a b : Nat}, W (permN l a) = W (permN l b) → W a = W b := by
  intro l hl a b h
  exact h
def symOK (_T : Nat) (l : List Nat) : Bool := l.all (fun i => Nat.blt i 5) && l.isEmpty
theorem perm_sound {u T k} (l : List Nat) (hT : symOK T l = true) (s : List Nat)
    (h : Impossible u (W T) k ((s.map (permN l)).map W).toFinset) : Impossible u (W T) k (s.map W).toFinset := by
  rw [show (s.map (permN l)) = s from List.map_id s] at h
  exact h
def only (l : List Nat) (p n a : Nat) : Bool :=
  Nat.blt p 64 && Nat.blt n 64 && l.all (fun x => !(Nat.testBit x p) || Nat.testBit x n || Nat.beq x a)
abbrev KwD := Empty
abbrev KwM := Empty
def mkKwM (q : KwD) : KwM := q
def kwOK (_T : Nat) (_q : KwD) : Bool := false
def kwFast (_l : List Nat) (_q : KwM) : Bool := false
theorem kw_sound {T k : Nat} {l : List Nat} (nd : (l.map W).Nodup) (size : l.length = k + 1) (lt : ∀ x ∈ l, x < 2 ^ 64) (q : KwD)
    (hT : kwOK T q = true) (h : kwFast l (mkKwM q) = true) : Impossible false (W T) k (l.map W).toFinset := by
  cases q
def ofL : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.add x (Nat.mul (ofL xs) 1152921504606846976)
theorem disjoint_add_eq_xor (x y : Nat) (h : x &&& y = 0) : x + y = x ^^^ y := by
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
theorem and_sub_eq_xor (a b : Nat) : b - (a &&& b) = (a &&& b) ^^^ b := by
  have h0 : (a &&& b) &&& ((a &&& b) ^^^ b) = 0 := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have h1 : (a &&& b) ^^^ ((a &&& b) ^^^ b) = b := by
    apply Nat.eq_of_testBit_eq; intro i
    simp only [Nat.testBit_xor, Nat.testBit_and]
    cases a.testBit i <;> cases b.testBit i <;> rfl
  have hadd := disjoint_add_eq_xor (a &&& b) ((a &&& b) ^^^ b) h0
  rw [h1] at hadd
  omega
theorem sub_land_lt {a b K : Nat} (ha : a < 2 ^ K) : Nat.sub a (Nat.land a b) < 2 ^ K :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) ha
theorem sub_land_tb (a b i : Nat) : (Nat.sub a (Nat.land a b)).testBit i = (a.testBit i && !(b.testBit i)) := by
  change (a - (a &&& b)).testBit i = _
  rw [Nat.and_comm a b]
  have he := and_sub_eq_xor b a
  rw [he, Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit i <;> cases b.testBit i <;> rfl
theorem sub_allM_lt {K v : Nat} : Nat.sub (2 ^ K - 1) v < 2 ^ K := by
  change (2 ^ K - 1) - v < 2 ^ K
  have hpos : 0 < 2 ^ K := Nat.two_pow_pos K
  omega
theorem allM_land_eq {K v : Nat} (hv : v < 2 ^ K) : Nat.land (2 ^ K - 1) v = v := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [tb_land, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < K
  · simp only [hi, decide_true, Bool.true_and]
  · have hv0 : v.testBit i = false := Nat.testBit_eq_false_of_lt (Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp only [hi, hv0, decide_false, Bool.false_and]
theorem sub_allM_tb {K v : Nat} (hv : v < 2 ^ K) {i : Nat} (hi : i < K) :
    (Nat.sub (2 ^ K - 1) v).testBit i = !(v.testBit i) := by
  conv_lhs => rw [← allM_land_eq hv]
  rw [sub_land_tb, Nat.testBit_two_pow_sub_one]
  simp only [hi, decide_true, Bool.true_and]
theorem exists_false_tb_of_lt_ne_all {K m : Nat} (hm : m < 2 ^ K) (hne : Nat.beq m (2 ^ K - 1) = false) :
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
def mkRep (N : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => Nat.add 1 (Nat.mul (mkRep N m) (Nat.pow 2 N))
theorem mul_mkRep_lt (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → Nat.mul x (mkRep N m) < 2 ^ (m * N)
  | 0, x, _ => by simp only [mkRep, Nat.zero_mul, Nat.pow_zero]; exact Nat.zero_lt_one
  | m + 1, x, hx => by
    have ih := mul_mkRep_lt N m x hx
    change x * (1 + mkRep N m * 2 ^ N) < 2 ^ ((m + 1) * N)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m), Nat.succ_mul, Nat.pow_add, Nat.mul_comm (2 ^ (m * N)) (2 ^ N)]
    have h1 : x * mkRep N m + 1 ≤ 2 ^ (m * N) := ih
    calc x + mkRep N m * x * 2 ^ N < 2 ^ N + mkRep N m * x * 2 ^ N := Nat.add_lt_add_right hx _
      _ = mkRep N m * x * 2 ^ N + 2 ^ N := Nat.add_comm _ _
      _ = (x * mkRep N m + 1) * 2 ^ N := by rw [Nat.mul_comm (mkRep N m) x, Nat.add_mul, Nat.one_mul]
      _ ≤ 2 ^ (m * N) * 2 ^ N := Nat.mul_le_mul_right _ h1
      _ = 2 ^ N * 2 ^ (m * N) := Nat.mul_comm _ _
theorem mul_mkRep_tb (N : Nat) : ∀ (m x : Nat), x < 2 ^ N → ∀ i j, i < m → j < N →
    (Nat.mul x (mkRep N m)).testBit (i * N + j) = x.testBit j
  | 0, _, _, i, _, hi, _ => by omega
  | m + 1, x, hx, i, j, hi, hj => by
    have e : Nat.mul x (mkRep N (m + 1)) = 2 ^ N * Nat.mul x (mkRep N m) + x := by
      change x * (1 + mkRep N m * 2 ^ N) = _
      rw [Nat.mul_add, Nat.mul_one, Nat.add_comm x, ← Nat.mul_assoc, Nat.mul_comm x (mkRep N m)]
      rw [Nat.mul_comm (mkRep N m) x, Nat.mul_comm (x * mkRep N m) (2 ^ N)]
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
      exact mul_mkRep_tb N m x hx i' j (by omega) hj
def packU (blkM pow2N : Nat) (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then blkM else 0) (Nat.mul (packU blkM pow2N w ms) pow2N)
theorem packU_lt (N w : Nat) : ∀ P : List Nat,
    packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2)) < 2 ^ (P.length * N)
  | [] => by simp only [List.map_nil, packU, List.length_nil, Nat.zero_mul, Nat.pow_zero, Nat.lt_one_iff]
  | p :: ps => by
    have ih := packU_lt N w ps
    simp only [List.map_cons, packU, List.length_cons, Nat.succ_mul, tbMask_pow2]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
        cases w.testBit p
        · exact Nat.two_pow_pos N
        · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (Nat.le_add_left N _))
    · change packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N < 2 ^ (ps.length * N + N)
      rw [Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos N)
theorem packU_tb (N w : Nat) : ∀ (P : List Nat) i j (hi : i < P.length) (_hj : j < N),
    (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))).testBit (i * N + j) = w.testBit P[i]
  | [], _, _, hi, _ => by simp only [List.length_nil, Nat.not_lt_zero] at hi
  | p :: ps, i, j, hi, hj => by
    simp only [List.map_cons, packU, tb_lor, tbMask_pow2]
    have hblk : (bif w.testBit p then Nat.sub (Nat.pow 2 N) 1 else 0) < 2 ^ N := by
      cases w.testBit p
      · exact Nat.two_pow_pos N
      · change (2 ^ N - 1) < 2 ^ N; exact Nat.sub_lt (Nat.two_pow_pos N) Nat.one_pos
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero]
      have h2 : (Nat.mul (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2))) (Nat.pow 2 N)).testBit j = false := by
        change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit j = false
        rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
          packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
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
      change (packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N).testBit (Nat.succ i' * N + j) = _
      rw [show packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) * 2 ^ N =
        packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (ps.map (Nat.pow 2)) <<< N from (Nat.shiftLeft_eq _ N).symm]
      rw [Nat.testBit_shiftLeft, Nat.succ_mul]
      have hge : i' * N + N + j ≥ N := by omega
      rw [decide_eq_true hge, Bool.true_and]
      have hsub : i' * N + N + j - N = i' * N + j := by omega
      rw [hsub]
      exact packU_tb N w ps i' j (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hi; exact hi) hj
def packVraw (w : Nat) : List Nat → Nat
  | [] => 0
  | m :: ms => Nat.lor (bif tbMask w m then 1 else 0) (Nat.mul (packVraw w ms) 2)
theorem packVraw_lt (w : Nat) : ∀ Q : List Nat, packVraw w (Q.map (Nat.pow 2)) < 2 ^ Q.length
  | [] => by simp only [List.map_nil, packVraw, List.length_nil, Nat.pow_zero, Nat.lt_one_iff]
  | q :: qs => by
    have ih := packVraw_lt w qs
    simp only [List.map_cons, packVraw, List.length_cons, Nat.pow_succ, tbMask_pow2]
    change ((bif w.testBit q then 1 else 0) ||| (packVraw w (qs.map (Nat.pow 2)) * 2)) < 2 ^ qs.length * 2
    rw [show 2 ^ qs.length * 2 = 2 ^ (qs.length + 1) by rw [Nat.pow_succ]]
    apply Nat.or_lt_two_pow
    · have h1 : (bif w.testBit q then 1 else 0) < 2 ^ 1 := by cases w.testBit q <;> decide
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) (by omega))
    · rw [Nat.pow_succ]; exact Nat.mul_lt_mul_of_pos_right ih (by decide)
theorem packVraw_tb (w : Nat) : ∀ (Q : List Nat) j (hj : j < Q.length),
    (packVraw w (Q.map (Nat.pow 2))).testBit j = w.testBit Q[j]
  | [], _, hj => by simp only [List.length_nil, Nat.not_lt_zero] at hj
  | q :: qs, j, hj => by
    simp only [List.map_cons, packVraw, tb_lor, tbMask_pow2]
    cases j with
    | zero =>
      simp only [List.getElem_cons_zero]
      have h2 : (Nat.mul (packVraw w (qs.map (Nat.pow 2))) 2).testBit 0 = false := by
        change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit 0 = false
        rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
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
      change (packVraw w (qs.map (Nat.pow 2)) * 2).testBit (j' + 1) = _
      rw [show packVraw w (qs.map (Nat.pow 2)) * 2 = packVraw w (qs.map (Nat.pow 2)) <<< 1 from (Nat.shiftLeft_eq _ 1).symm, Nat.testBit_shiftLeft]
      simp only [show decide (j' + 1 ≥ 1) = true by simp, Bool.true_and, Nat.add_sub_cancel]
      exact packVraw_tb w qs j' (by simp only [List.length_cons, Nat.add_lt_add_iff_right] at hj; exact hj)
theorem killMask_sound {T k : Nat} {uB : Bool} {P Q l : List Nat} {mask : Nat}
    (hP : P.all (fun p => Nat.blt p 64 && T.testBit p) = true)
    (hQ : Q.all (fun q => Nat.blt q 64 && !(T.testBit q)) = true)
    (hlt : mask < 2 ^ (P.length * Q.length))
    (hne : Nat.beq mask (2 ^ (P.length * Q.length) - 1) = false)
    (hcov : ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
      mask.testBit (i * Q.length + j) = false →
      if uB = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true) :
    Impossible uB (W T) k (l.map W).toFinset := by
  obtain ⟨idx, hidx, htb⟩ := exists_false_tb_of_lt_ne_all hlt hne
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
  · obtain ⟨v, hv, hvp, hvq⟩ := mono_row_difference run rfl (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W]; exact hpi.2) (by rw [bit_W]; exact hqj.2)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    rw [bit_W] at hvp hvq
    have hwx := hw0 x hx
    simp only [hvp, hvq, Bool.not_true, Bool.false_or] at hwx; exact Bool.noConfusion hwx
  · obtain ⟨v, hv, hne'⟩ := live_row_difference run (r := ⟨P[i], hpi.1⟩) (s := ⟨Q[j], hqj.1⟩)
      (by rw [bit_W, bit_W, hpi.2, hqj.2]; decide)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    apply hne'; rw [bit_W, bit_W]; exact hw0 x hx
def grp16 : Nat → List α → List α → List (List α)
  | _, acc, [] => bif acc.isEmpty then [] else [acc.reverse]
  | 0, acc, x :: xs => acc.reverse :: grp16 15 [x] xs
  | n + 1, acc, x :: xs => grp16 n (x :: acc) xs
def toC16 (l : List α) : List (List α) := grp16 16 [] l
theorem grp16_mem {l : List α} : ∀ {k : Nat} {acc : List α} {b : List α} {x : α},
    b ∈ grp16 k acc l → x ∈ b → x ∈ acc ∨ x ∈ l := by
  induction l with
  | nil =>
    intro k acc b x hb hx; unfold grp16 at hb
    cases he : acc.isEmpty
    · rw [he, Bool.cond_false, List.mem_singleton] at hb; subst hb; exact Or.inl (List.mem_reverse.mp hx)
    · rw [he, Bool.cond_true] at hb; cases hb
  | cons y ys ih =>
    intro k acc b x hb hx
    cases k with
    | zero =>
      unfold grp16 at hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Or.inl (List.mem_reverse.mp hx)
      · rcases ih hb hx with h | h
        · rw [List.mem_singleton] at h; subst h; exact Or.inr (List.mem_cons_self ..)
        · exact Or.inr (List.mem_cons_of_mem _ h)
    | succ n =>
      unfold grp16 at hb
      rcases ih hb hx with h | h
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (List.mem_cons_self ..)
        · exact Or.inl h
      · exact Or.inr (List.mem_cons_of_mem _ h)
theorem toC16_mem {l b : List α} {x : α} (hb : b ∈ toC16 l) (hx : x ∈ b) : x ∈ l := by
  rcases grp16_mem hb hx with h | h
  · cases h
  · exact h
def get16 (cs : List (List α)) (i : Nat) : Option α :=
  match nth cs (Nat.div i 16) with
  | some blk => nth blk (Nat.mod i 16)
  | none => none
theorem get16_mem {l : List α} {i : Nat} {x : α} (h : get16 (toC16 l) i = some x) : x ∈ l := by
  unfold get16 at h
  cases hb : nth (toC16 l) (Nat.div i 16) with
  | none => rw [hb] at h; cases h
  | some blk => rw [hb] at h; exact toC16_mem (nth_mem hb) (nth_mem h)
abbrev Tabs := List CutV × List KwD × List (List Nat) × List Nat × List Nat
def Tabs.cuts (t : Tabs) : List CutV := t.1
def Tabs.kws (t : Tabs) : List KwD := t.2.1
def Tabs.perms (t : Tabs) : List (List Nat) := t.2.2.1
def Tabs.mts (t : Tabs) : List Nat := t.2.2.2.1
def Tabs.xts (t : Tabs) : List Nat := t.2.2.2.2
def hintOK (u : Bool) (k n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (rest : List Nat) (a b z : Nat) (ka kb : Bool) (i : Nat) : Bool :=
  bif Nat.blt i n0 then (match get16 cuts i with
    | some c => cutEval u k rest a b z ka kb c
    | none => false)
  else bif Nat.blt i n1 then
    if !u && Nat.beq (Nat.add rest.length (Nat.add (bl ka) (bl kb))) k then
      match get16 kwms (Nat.sub i n0) with
      | some q => kwFast (kidRaw rest a b z ka kb) q
      | none => false
    else false
  else
    let d := Nat.sub i n1
    match nth perms (Nat.div d nl), get16 nx (Nat.mod d nl) with
    | some l, some s =>
      let kd := kidRaw rest a b z ka kb
      Nat.beq kd.length s.length &&
      (bif l.isEmpty then kd.all (fun w => mem1 w s) else kd.all (fun w => mem1 (permN l w) s))
    | _, _ => false
def suffOr : List (Nat × Nat × Nat × Nat) → List Nat
  | [] => [0]
  | (_, _, _, kw) :: ws => match suffOr ws with | [] => [kw] | sf :: sfs => Nat.lor kw sf :: sf :: sfs
def chkBr (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (prefWs bsWs : List Nat) (a b z : Nat) (ka kb : Bool) (m : Nat) (hs : List Nat) : Option (List Nat) :=
  if Nat.blt k (Nat.add rlen (Nat.add (bl ka) (bl kb))) || !(Nat.beq m allM) then some hs
  else match hs with
    | h :: hs' => if hintOK u k n0 n1 nl cuts kwms perms nx (prefWs ++ bsWs) a b z ka kb h then some hs' else none
    | [] => none
def chkOpKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (a b z kaM kbM kRest kz : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  let m0 := Nat.lor kRest kz
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => none
  | some hs1 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
  | none => none
  | some hs2 =>
  match chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
  | none => none
  | some hs3 =>
  chkBr u allM k rlen n0 n1 nl cuts kwms perms nx prefWs bsWs a b z false false m0 hs3
def pairKill (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM b ub vb kbM kRest : Nat) (prefWs bsWs hs : List Nat) : Option (List Nat) :=
  bif u then
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    match (if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
    | none => none
    | some hs2 =>
    let z2 := Nat.xor a (Nat.land a b)
    match (if Nat.beq z2 0 || Nat.beq z2 full || mem1 z2 s then some hs2
      else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z2 kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
    | none => none
    | some hs3 =>
    let z3 := Nat.xor b (Nat.land a b)
    if Nat.beq z3 0 || Nat.beq z3 full || mem1 z3 s then some hs3
    else chkOpKill true allM k rlen n0 n1 nl cuts kwms perms nx a b z3 kaM kbM kRest (Nat.xor (Nat.sub ub (Nat.land ub ua)) (Nat.sub vb (Nat.land vb va))) prefWs bsWs hs3
  else
    let z0 := Nat.land a b
    match (if Nat.beq z0 0 || Nat.beq z0 full || mem1 z0 s then some hs
      else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z0 kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => none
    | some hs1 =>
    let z1 := Nat.lor a b
    if Nat.beq z1 0 || Nat.beq z1 full || mem1 z1 s then some hs1
    else chkOpKill false allM k rlen n0 n1 nl cuts kwms perms nx a b z1 kaM kbM kRest (Nat.land (Nat.lor ua ub) (Nat.land va vb)) prefWs bsWs hs1
def goBK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (a ua va kaM : Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (b, ub, vb, kbM) :: bs, _ :: bsWs, _ :: sfs, prefK, hs =>
    let sfAfter := match sfs with | x :: _ => x | [] => 0
    let kRest := Nat.lor prefK sfAfter
    match pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM b ub vb kbM kRest prefWs bsWs hs with
    | none => none
    | some hs' => goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (b :: prefWs) bs bsWs sfs (Nat.lor prefK kbM) hs'
  | _, _, _, _, hs => some hs
def goAK (u : Bool) (allM k rlen n0 n1 nl : Nat) (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s : List Nat) (prefWs : List Nat) :
    List (Nat × Nat × Nat × Nat) → List Nat → List Nat → Nat → List Nat → Option (List Nat)
  | [], _, _, _, hs => some hs
  | (a, ua, va, kaM) :: as, _ :: asWs, _ :: sfs, prefK, hs =>
    match goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs as asWs sfs prefK hs with
    | none => none
    | some hs' => goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (a :: prefWs) as asWs sfs (Nat.lor prefK kaM) hs'
  | _, _, _, _, hs => some hs
def mkWI (u : Bool) (blkM pow2N repM allM : Nat) (PM QM : List Nat) (w : Nat) : Nat × Nat × Nat × Nat :=
  let uw := packU blkM pow2N w PM
  let vw := Nat.mul (packVraw w QM) repM
  let vw' := bif u then vw else Nat.sub allM vw
  (w, uw, vw', bif u then Nat.xor uw vw' else Nat.land uw vw')
def stOK (u : Bool) (T : Nat) (k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM))
    (perms : List (List Nat)) (nx : List (List (List Nat)))
    (s hs : List Nat) : Option (List Nat) :=
  if !(asc s && !(mem1 T s)) then none
  else
    let winfo := s.map (mkWI u blkM pow2N repM allM PM QM)
    goAK u allM k (s.length - 2) n0 n1 nl cuts kwms perms nx s [] winfo s (suffOr winfo) 0 hs
def levelLoop (u : Bool) (T k n0 n1 nl blkM pow2N repM allM : Nat) (PM QM : List Nat)
    (cuts : List (List CutV)) (kwms : List (List KwM)) (perms : List (List Nat)) (nx : List (List (List Nat))) :
    List (List Nat) → List Nat → Bool
  | [], _ => true
  | s :: ss, hs =>
    match stOK u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx s hs with
    | none => false
    | some hs' => levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms perms nx ss hs'
abbrev TabsP (u : Bool) (R : List Nat) (T : Nat) (t : Tabs) : Prop :=
  (∀ c ∈ t.cuts, CutP u R T c) ∧ t.kws.all (kwOK T) = true ∧ t.perms.all (symOK T) = true ∧
  t.mts.all (fun p => Nat.blt p 64 && T.testBit p) = true ∧
  t.xts.all (fun n => Nat.blt n 64 && !(T.testBit n)) = true
def tabsRestOK (T : Nat) (t : Tabs) : Bool :=
  t.kws.all (kwOK T) && t.perms.all (symOK T) &&
  t.mts.all (fun p => Nat.blt p 64 && tbF T p) &&
  t.xts.all (fun n => Nat.blt n 64 && !(tbF T n))
theorem mkTabsP {u R T t} (hc : ∀ c ∈ t.cuts, CutP u R T c) (h : tabsRestOK T t = true) : TabsP u R T t := by
  simp only [tabsRestOK, tbF_eq, Bool.and_eq_true] at h
  exact ⟨hc, h.1.1.1, h.1.1.2, h.1.2, h.2⟩
theorem hint_sound {u R T t k next o rest a b ja jb i} (ht : TabsP u R T t)
    (hn : ∀ s ∈ next, Impossible u (W T) k (s.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW rest a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, x < 2 ^ 64)
    (hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) rest a b (nb o a b) ja jb i = true) :
    Impossible u (W T) k (kidW rest a b (nb o a b) ja jb).toFinset := by
  unfold hintOK at hi
  dsimp only at hi
  cases h1 : Nat.blt i t.cuts.length
  · rw [h1, Bool.cond_false] at hi
    cases h2 : Nat.blt i (t.cuts.length + t.kws.length)
    · rw [h2, Bool.cond_false] at hi
      cases hp1 : nth t.perms (Nat.div (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
      | none => rw [hp1] at hi; exact Bool.noConfusion hi
      | some l =>
        cases hn1 : get16 (toC16 next) (Nat.mod (Nat.sub i (t.cuts.length + t.kws.length)) next.length) with
        | none => rw [hp1, hn1] at hi; exact Bool.noConfusion hi
        | some s =>
          rw [hp1, hn1] at hi
          dsimp only at hi
          simp only [Bool.and_eq_true] at hi
          obtain ⟨hlen, hall0⟩ := hi
          have hall : ∀ x ∈ kidRaw rest a b (nb o a b) ja jb, mem1 (permN l x) s = true := by
            cases hel : l.isEmpty
            · rw [hel, Bool.cond_false, List.all_eq_true] at hall0; exact hall0
            · rw [hel, Bool.cond_true, List.all_eq_true] at hall0
              have hl0 : l = [] := by cases l with | nil => rfl | cons _ _ => exact False.elim (Bool.false_ne_true hel)
              subst hl0; exact hall0
          have hsym := List.all_eq_true.mp ht.2.2.1 l (nth_mem hp1)
          have hlt5 : ∀ j ∈ l, j < 5 := by
            simp only [symOK, Bool.and_eq_true, List.all_eq_true, Nat.blt_eq] at hsym; exact hsym.1
          rw [← kidRaw_fin]
          apply perm_sound l hsym
          have hsub : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset ⊆ (s.map W).toFinset := by
            intro v hv
            rw [List.mem_toFinset, List.mem_map] at hv
            obtain ⟨y, hy, rfl⟩ := hv
            rw [List.mem_map] at hy
            obtain ⟨x, hx, rfl⟩ := hy
            have hm := hall x hx
            obtain ⟨y, hy, he⟩ := List.any_eq_true.mp hm
            rw [List.mem_toFinset]
            exact List.mem_map.mpr ⟨y, hy, by rw [Nat.eq_of_beq_eq_true he]⟩
          have ndp : (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).Nodup := by
            have hgen : ∀ kr : List Nat, (kr.map W).Nodup → ((kr.map (permN l)).map W).Nodup := by
              intro kr
              induction kr with
              | nil => intro _; exact List.nodup_nil
              | cons x xs ih =>
                intro hd
                simp only [List.map_cons, List.nodup_cons, List.mem_map] at hd ⊢
                refine ⟨?_, ih hd.2⟩
                rintro ⟨_, ⟨y, hy, rfl⟩, he⟩
                exact hd.1 ⟨y, hy, permN_inj l hlt5 he⟩
            exact hgen _ (kidRaw_nd nk)
          have hcard : (s.map W).toFinset.card ≤ (((kidRaw rest a b (nb o a b) ja jb).map (permN l)).map W).toFinset.card := by
            rw [List.toFinset_card_of_nodup ndp, List.length_map, List.length_map, Nat.eq_of_beq_eq_true hlen]
            have hle := List.toFinset_card_le (s.map W)
            rw [List.length_map] at hle
            exact hle
          rw [Finset.eq_of_subset_of_card_le hsub hcard]
          exact hn s (get16_mem hn1)
    · rw [h2, Bool.cond_true] at hi
      by_cases hkwu : (!u && Nat.beq (Nat.add rest.length (Nat.add (bl ja) (bl jb))) k) = true
      · simp only [hkwu, ite_true] at hi
        cases hg : get16 (toC16 (t.kws.map mkKwM)) (Nat.sub i t.cuts.length) with
        | none => rw [hg] at hi; exact Bool.noConfusion hi
        | some qm =>
          rw [hg] at hi
          dsimp only at hi
          rw [← kidRaw_fin]
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp (get16_mem hg)
          have hqok : kwOK T q = true := List.all_eq_true.mp ht.2.1 q hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hkwu
          obtain ⟨hu, hlen⟩ := hkwu
          have hlen' : (kidRaw rest a b (nb o a b) ja jb).length = k + 1 := by
            rw [kidRaw_len]
            have e := Nat.eq_of_beq_eq_true hlen
            cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, List.length_map, bl, Bool.cond_true, Bool.cond_false, Nat.add_eq] at e ⊢ <;> omega
          subst hu
          exact kw_sound (kidRaw_nd nk) hlen' sub q hqok hi
      · simp only [hkwu] at hi; exact False.elim (Bool.noConfusion hi)
  · rw [h1, Bool.cond_true] at hi
    cases hg : get16 (toC16 t.cuts) i with
    | none => rw [hg] at hi; exact Bool.noConfusion hi
    | some q => rw [hg] at hi; exact cut_sound (ht.1 q (get16_mem hg)) ho4 nk hi
def WInv (u : Bool) (P Q : List Nat) (x : Nat × Nat × Nat × Nat) : Prop :=
  x.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.1 < 2 ^ (P.length * Q.length) ∧
  x.2.2.2 < 2 ^ (P.length * Q.length) ∧
  x.1 < 2 ^ 64 ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
    x.2.1.testBit (i * Q.length + j) = x.1.testBit P[i] ∧
    x.2.2.1.testBit (i * Q.length + j) = (if u = true then x.1.testBit Q[j] else !(x.1.testBit Q[j])) ∧
    x.2.2.2.testBit (i * Q.length + j) = (if u = true then (x.1.testBit P[i] != x.1.testBit Q[j]) else (x.1.testBit P[i] && !(x.1.testBit Q[j])))
def KMaskCov (u : Bool) (P Q : List Nat) (mask : Nat) (l : List Nat) : Prop :=
  mask < 2 ^ (P.length * Q.length) ∧
  ∀ i j (_hi : i < P.length) (_hj : j < Q.length), ∀ w ∈ l,
    mask.testBit (i * Q.length + j) = false →
    if u = true then w.testBit P[i] = w.testBit Q[j] else (!(w.testBit P[i]) || w.testBit Q[j]) = true
theorem kmCov_zero (u : Bool) (P Q : List Nat) : KMaskCov u P Q 0 [] :=
  ⟨Nat.two_pow_pos _, fun _ _ _ _ _ hw => by cases hw⟩
theorem kmCov_lor {u P Q m1 m2 l1 l2} (h1 : KMaskCov u P Q m1 l1) (h2 : KMaskCov u P Q m2 l2) :
    KMaskCov u P Q (Nat.lor m1 m2) (l1 ++ l2) := by
  refine ⟨Nat.or_lt_two_pow h1.1 h2.1, fun i j hi hj w hw hm => ?_⟩
  rw [tb_lor, Bool.or_eq_false_iff] at hm
  rcases List.mem_append.mp hw with hw | hw
  · exact h1.2 i j hi hj w hw hm.1
  · exact h2.2 i j hi hj w hw hm.2
theorem kmCov_single {u P Q x} (hx : WInv u P Q x) : KMaskCov u P Q x.2.2.2 [x.1] := by
  refine ⟨hx.2.2.1, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have htb := (hx.2.2.2.2 i j hi hj).2.2
  rw [hm] at htb
  cases hu : u <;> simp only [hu, Bool.false_eq_true, ite_false, ite_true] at htb ⊢
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
  · cases hx1 : x.1.testBit P[i] <;> cases hx2 : x.1.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [hx1, hx2] at htb; exact htb))
theorem wInv_mk (u : Bool) (P Q : List Nat) {w : Nat} (hw : w < 2 ^ 64) :
    let vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep Q.length P.length)
    let vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul P.length Q.length)) 1) vw
    WInv u P Q (w, packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2)),
      vw',
      bif u then Nat.xor (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw'
      else Nat.land (packU (Nat.sub (Nat.pow 2 Q.length) 1) (Nat.pow 2 Q.length) w (P.map (Nat.pow 2))) vw') := by
  set M := P.length; set N := Q.length
  set uw := packU (Nat.sub (Nat.pow 2 N) 1) (Nat.pow 2 N) w (P.map (Nat.pow 2))
  set vw := Nat.mul (packVraw w (Q.map (Nat.pow 2))) (mkRep N M)
  set vw' := bif u then vw else Nat.sub (Nat.sub (Nat.pow 2 (Nat.mul M N)) 1) vw
  have huw : uw < 2 ^ (M * N) := packU_lt N w P
  have hvw : vw < 2 ^ (M * N) := mul_mkRep_lt N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q)
  have hall : Nat.sub (Nat.pow 2 (Nat.mul M N)) 1 = 2 ^ (M * N) - 1 := rfl
  have hvw' : vw' < 2 ^ (M * N) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, hall]; exact sub_allM_lt
    · simp only [vw', hu, Bool.cond_true]; exact hvw
  have hkw : (bif u then Nat.xor uw vw' else Nat.land uw vw') < 2 ^ (M * N) := by
    cases u
    · exact Nat.and_lt_two_pow _ hvw'
    · exact Nat.xor_lt_two_pow huw hvw'
  refine ⟨huw, hvw', hkw, hw, fun i j hi hj => ?_⟩
  have etu := packU_tb N w P i j hi hj
  have etv : vw.testBit (i * N + j) = w.testBit Q[j] := by
    rw [mul_mkRep_tb N M (packVraw w (Q.map (Nat.pow 2))) (packVraw_lt w Q) i j hi hj, packVraw_tb w Q j hj]
  have hlt_idx : i * N + j < M * N := by
    calc i * N + j < i * N + N := Nat.add_lt_add_left hj _
      _ = (i + 1) * N := by rw [Nat.succ_mul]
      _ ≤ M * N := Nat.mul_le_mul_right N hi
  have etv' : vw'.testBit (i * N + j) = (if u = true then w.testBit Q[j] else !(w.testBit Q[j])) := by
    cases hu : u
    · simp only [vw', hu, Bool.cond_false, Bool.false_eq_true, ↓reduceIte]
      rw [hall, sub_allM_tb hvw hlt_idx, etv]
    · simp only [vw', hu, Bool.cond_true, ↓reduceIte]; exact etv
  refine ⟨etu, etv', ?_⟩
  cases u
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_false, tb_land, etu, etv']
    simp only [Bool.false_eq_true, ↓reduceIte]
  · dsimp only [M, N, vw'] at etu etv' ⊢
    rw [Bool.cond_true, tb_xor, etu, etv']
    simp only [↓reduceIte]
theorem suffOr_ok (u : Bool) (P Q : List Nat) : ∀ (ws : List (Nat × Nat × Nat × Nat)),
    (∀ x ∈ ws, WInv u P Q x) →
    KMaskCov u P Q ((suffOr ws).headD 0) (ws.map Prod.fst)
  | [], _ => kmCov_zero u P Q
  | x :: xs, hxs => by
    have ih := suffOr_ok u P Q xs (fun y hy => hxs y (List.mem_cons_of_mem _ hy))
    have hx := kmCov_single (hxs x (List.mem_cons_self ..))
    unfold suffOr
    cases hs : suffOr xs with
    | nil =>
      rw [hs] at ih
      simp only [List.headD_nil] at ih ⊢
      have hlz : Nat.lor x.2.2.2 0 = x.2.2.2 := Nat.eq_of_testBit_eq fun i => by rw [tb_lor, Nat.zero_testBit, Bool.or_false]
      rw [List.headD_cons, List.map_cons, ← hlz, ← List.singleton_append]
      exact kmCov_lor hx ih
    | cons sf tl =>
      rw [hs] at ih
      simp only [List.headD_cons] at ih ⊢
      simpa only [List.map_cons, List.singleton_append] using kmCov_lor hx ih
theorem kz_cov_raw {u : Bool} {P Q : List Nat} {z kz : Nat}
    (hk_lt : kz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      kz.testBit (i * Q.length + j) =
        (if u = true then (z.testBit P[i] != z.testBit Q[j]) else (z.testBit P[i] && !(z.testBit Q[j])))) :
    KMaskCov u P Q kz [z] := by
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  have eb := hz_bit i j hi hj
  rw [hm] at eb
  cases hu : u <;> simp only [hu, ite_true, ite_false, Bool.false_eq_true] at eb ⊢
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
  · cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at eb; exact eb))
theorem kz_cov {u : Bool} {P Q : List Nat} {z uz vz : Nat}
    (hu_lt : uz < 2 ^ (P.length * Q.length)) (hv_lt : vz < 2 ^ (P.length * Q.length))
    (hz_bit : ∀ i j (_hi : i < P.length) (_hj : j < Q.length),
      uz.testBit (i * Q.length + j) = z.testBit P[i] ∧ vz.testBit (i * Q.length + j) = z.testBit Q[j]) :
    KMaskCov u P Q (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ (P.length * Q.length) - 1) vz)) [z] := by
  set K := P.length * Q.length
  have hk_lt : (bif u then Nat.xor uz vz else Nat.land uz (Nat.sub (2 ^ K - 1) vz)) < 2 ^ K := by
    cases u
    · exact Nat.and_lt_two_pow _ sub_allM_lt
    · exact Nat.xor_lt_two_pow hu_lt hv_lt
  refine ⟨hk_lt, fun i j hi hj w hw hm => ?_⟩
  rw [List.mem_singleton] at hw; subst hw
  obtain ⟨eu, ev⟩ := hz_bit i j hi hj
  have hlt_idx : i * Q.length + j < K := by
    calc i * Q.length + j < i * Q.length + Q.length := Nat.add_lt_add_left hj _
      _ = (i + 1) * Q.length := by rw [Nat.succ_mul]
      _ ≤ P.length * Q.length := Nat.mul_le_mul_right Q.length hi
  cases hu : u <;> simp only [hu, Bool.cond_false, Bool.cond_true, Bool.false_eq_true, ite_false, ite_true] at hm ⊢
  · rw [tb_land, sub_allM_tb hv_lt hlt_idx, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
  · rw [tb_xor, eu, ev] at hm
    cases h1 : w.testBit P[i] <;> cases h2 : w.testBit Q[j] <;>
      (first | rfl | exact Bool.noConfusion (by simp only [h1, h2] at hm; exact hm))
theorem kidW_append_fin (rest : List Nat) (a b z : Nat) (ja jb : Bool) :
    ((rest ++ z :: kept ja a (kept jb b [])).map W).toFinset = (kidW rest a b z ja jb).toFinset := by
  ext v; cases ja <;> cases jb <;> simp only [kidW, kept, Bool.false_eq_true, ite_true, ite_false, List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union, Finset.mem_insert, Finset.notMem_empty, or_false] <;> simp only [or_comm, or_left_comm, or_assoc]
theorem chkBr_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {m : Nat} {prefWs bsWs hs hs' : List Nat} {extra : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ho4 : opOK u o = true) (nk : (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).Nodup)
    (sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b (nb o a b) ja jb, x < 2 ^ 64)
    (rlen_eq : s.length - 2 = (prefWs ++ bsWs).length) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (hmc : KMaskCov u t.mts t.xts m ((prefWs ++ bsWs) ++ extra))
    (hefin : (((prefWs ++ bsWs) ++ extra).map W).toFinset = (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset)
    (hbr : chkBr u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      prefWs bsWs a b (nb o a b) ja jb m hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  unfold chkBr at hbr
  cases hc : Nat.blt k (Nat.add (s.length - 2) (Nat.add (bl ja) (bl jb))) || !(Nat.beq m (2 ^ (t.mts.length * t.xts.length) - 1))
  · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hbr
    cases hs with
    | nil => cases hbr
    | cons h hs'' =>
      dsimp only at hbr
      cases hi : hintOK u k t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) (prefWs ++ bsWs) a b (nb o a b) ja jb h
      · rw [hi] at hbr; cases hbr
      · exact hint_sound ht hn ho4 nk sub hi
  · simp only [Bool.or_eq_true, Bool.not_eq_true'] at hc
    rcases hc with hsz | hkm
    · exfalso; rw [Nat.blt_eq] at hsz; change k < s.length - 2 + (bl ja + bl jb) at hsz; rw [rlen_eq] at hsz; omega
    · rw [← hefin]; exact killMask_sound ht.2.2.2.1 ht.2.2.2.2 hmc.1 hkm hmc.2
theorem chkOpKill_ok {u : Bool} {R : List Nat} {T0 : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a b o : Nat} {ja jb : Bool}
    {kaM kbM kRest kz : Nat} {prefWs bsWs hs hs' : List Nat}
    (ht : TabsP u R T0 t) (hn : ∀ sx ∈ next, Impossible u (W T0) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s)
    (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha_lt : a < 2 ^ 64) (hb_lt : b < 2 ^ 64)
    (hfresh : W (nb o a b) ∉ s.map W)
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hka : KMaskCov u t.mts t.xts kaM [a]) (hkb : KMaskCov u t.mts t.xts kbM [b])
    (hkz : KMaskCov u t.mts t.xts kz [nb o a b])
    (hchk : chkOpKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      a b (nb o a b) kaM kbM kRest kz prefWs bsWs hs = some hs') :
    Impossible u (W T0) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have _ := R
  set z := nb o a b
  have opk : opOK u o = true := by
    cases u
    · rcases ho4 with h | ⟨h, _⟩
      · simpa only [opOK, Bool.false_or, Nat.blt_eq] using h
      · exact Bool.noConfusion h
    · rfl
  have ndp : ((a :: b :: (prefWs ++ bsWs)).map W).Nodup := (hperm.map W).nodup_iff.mpr ndW
  simp only [List.map_cons, List.nodup_cons, List.mem_cons, not_or] at ndp
  have nk : (kidW (prefWs ++ bsWs) a b z ja jb).Nodup := by
    have n1 := kept_nd jb (W b) _ ndp.2.2 ndp.2.1
    have n2 : W a ∉ kept jb (W b) ((prefWs ++ bsWs).map W) := by
      cases jb
      · exact ndp.1.2
      · simp only [kept, ite_true, List.mem_cons, not_or]; exact ndp.1
    refine List.nodup_cons.mpr ⟨?_, kept_nd ja _ _ n1 n2⟩
    intro hm; apply hfresh
    have sub : W z ∈ (a :: b :: (prefWs ++ bsWs)).map W := by
      rcases mem_kept hm with h | h
      · rw [h]; exact List.mem_cons_self ..
      · rcases mem_kept h with h | h
        · rw [h]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h)
    exact (hperm.map W).mem_iff.mp sub
  have sub : ∀ x ∈ kidRaw (prefWs ++ bsWs) a b z ja jb, x < 2 ^ 64 := by
    intro x hx'
    rcases mem_kidRaw hx' with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩ | hx'
    · have la : Nat.land a b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.and_le_left) ha_lt
      dsimp only [z, nb]
      cases Nat.beq o 0 <;> cases Nat.beq o 1 <;> cases Nat.beq o 2 <;>
        first | exact la | exact Nat.or_lt_two_pow ha_lt hb_lt | exact Nat.xor_lt_two_pow ha_lt la | exact Nat.xor_lt_two_pow hb_lt la
    · exact ha_lt
    · exact hb_lt
    · exact hlt_s x (hperm.mem_iff.mp (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx')))
  unfold chkOpKill at hchk
  dsimp only at hchk
  have rlen_eq : s.length - 2 = (prefWs ++ bsWs).length := by
    have hp := hperm.length_eq; simp only [List.length_cons] at hp; omega
  set allM := 2 ^ (t.mts.length * t.xts.length) - 1
  set n0 := t.cuts.length
  set n1 := t.cuts.length + t.kws.length
  set nl := next.length
  set cuts := toC16 t.cuts
  set kwms := toC16 (t.kws.map mkKwM)
  set nx := toC16 next
  set m0 := Nat.lor kRest kz
  cases h1 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true true (Nat.lor m0 (Nat.lor kaM kbM)) hs with
  | none => rw [h1] at hchk; cases hchk
  | some hs1 =>
    rw [h1] at hchk; dsimp only at hchk
    cases h2 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z true false (Nat.lor m0 kaM) hs1 with
    | none => rw [h2] at hchk; cases hchk
    | some hs2 =>
      rw [h2] at hchk; dsimp only at hchk
      cases h3 : chkBr u allM k (s.length - 2) n0 n1 nl cuts kwms t.perms nx prefWs bsWs a b z false true (Nat.lor m0 kbM) hs2 with
      | none => rw [h3] at hchk; cases hchk
      | some hs3 =>
        rw [h3] at hchk; dsimp only at hchk
        cases ja <;> cases jb
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (kmCov_lor hkR hkz) (kidW_append_fin (prefWs ++ bsWs) a b z false false) hchk
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hkb; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z false true) h3
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) hka; rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true false) h2
        · exact chkBr_ok ht hn opk nk sub rlen_eq hfit (by have h := kmCov_lor (kmCov_lor hkR hkz) (kmCov_lor hka hkb); rwa [List.append_assoc] at h) (kidW_append_fin (prefWs ++ bsWs) a b z true true) h1
theorem pairKill_ok {u : Bool} {R : List Nat} {T : Nat} {t : Tabs} {k : Nat}
    {next : List (List Nat)} {s : List Nat} {a ua va kaM b ub vb kbM kRest o : Nat} {ja jb : Bool}
    {prefWs bsWs hs hs_out : List Nat}
    (ht : TabsP u R T t) (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (ndW : (s.map W).Nodup) (hlt_s : ∀ x ∈ s, x < 2 ^ 64) (ho4 : allowed u o)
    (hperm : (a :: b :: (prefWs ++ bsWs)).Perm s) (hfit : (prefWs ++ bsWs).length + (bl ja + bl jb) ≤ k)
    (ha : WInv u t.mts t.xts (a, ua, va, kaM)) (hb : WInv u t.mts t.xts (b, ub, vb, kbM))
    (hkR : KMaskCov u t.mts t.xts kRest (prefWs ++ bsWs))
    (hfresh : W (nb o a b) ∉ s.map W) (hnot0 : W (nb o a b) ≠ zero) (hnot1 : W (nb o a b) ≠ one)
    (hpk : pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
      t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
      s a ua va kaM b ub vb kbM kRest prefWs bsWs hs = some hs_out) :
    Impossible u (W T) k (kidW (prefWs ++ bsWs) a b (nb o a b) ja jb).toFinset := by
  have chk1 := fun hs1 hs2 kz hkz hchk =>
    chkOpKill_ok ht hn ndW hlt_s ho4 hperm hfit ha.2.2.2.1 hb.2.2.2.1 hfresh hkR (kmCov_single ha) (kmCov_single hb) (kz := kz) hkz (hs := hs1) (hs' := hs2) hchk
  have ha_u := fun i j hi hj => (ha.2.2.2.2 i j hi hj).1
  have ha_v := fun i j hi hj => (ha.2.2.2.2 i j hi hj).2.1
  have hb_u := fun i j hi hj => (hb.2.2.2.2 i j hi hj).1
  have hb_v := fun i j hi hj => (hb.2.2.2.2 i j hi hj).2.1
  dsimp only at ha_u ha_v hb_u hb_v
  unfold pairKill at hpk
  cases u
  · simp only [Bool.cond_false] at hpk
    simp only [Bool.false_eq_true, ↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill false (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.land (Nat.land ua ub) (Nat.lor va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      rcases ho4 with ho2 | ⟨hf, _⟩
      · have ho01 : o = 0 ∨ o = 1 := by omega
        rcases ho01 with rfl | rfl
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
          have hkz := kz_cov_raw (u := false) (z := nb 0 a b) (kz := Nat.land (Nat.land ua ub) (Nat.lor va vb))
            (Nat.and_lt_two_pow (Nat.land ua ub) (Nat.or_lt_two_pow ha.2.1 hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_land, tb_lor, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.land a b).testBit _ && !((Nat.land a b).testBit _)))
            rw [tb_land, tb_land]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs hs1 _ hkz hr0
        · have hns := not_skip_of hnot0 hnot1 hfresh
          change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
          simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
          have hkz := kz_cov_raw (u := false) (z := nb 1 a b) (kz := Nat.land (Nat.lor ua ub) (Nat.land va vb))
            (Nat.and_lt_two_pow (Nat.lor ua ub) (Nat.and_lt_two_pow va hb.2.1)) (fun i j hi hj => by
            rw [tb_land, tb_lor, tb_land, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
            change _ = (if false = true then _ else ((Nat.lor a b).testBit _ && !((Nat.lor a b).testBit _)))
            rw [tb_lor, tb_lor]; cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl)
          exact chk1 hs1 hs_out _ hkz hpk
      · exact Bool.noConfusion hf
  · simp only [Bool.cond_true] at hpk
    simp only [↓reduceIte] at ha_v hb_v
    cases hr0 : (if Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s then some hs
        else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          a b (Nat.land a b) kaM kbM kRest (Nat.xor (Nat.land ua ub) (Nat.land va vb)) prefWs bsWs hs) with
    | none => rw [hr0] at hpk; cases hpk
    | some hs1 =>
      rw [hr0] at hpk; dsimp only at hpk
      cases hr1 : (if Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s then some hs1
          else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
            t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
            a b (Nat.lor a b) kaM kbM kRest (Nat.xor (Nat.lor ua ub) (Nat.lor va vb)) prefWs bsWs hs1) with
      | none => rw [hr1] at hpk; cases hpk
      | some hs2 =>
        rw [hr1] at hpk; dsimp only at hpk
        cases hr2 : (if Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s then some hs2
            else chkOpKill true (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
              t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
              a b (Nat.xor a (Nat.land a b)) kaM kbM kRest (Nat.xor (Nat.sub ua (Nat.land ua ub)) (Nat.sub va (Nat.land va vb))) prefWs bsWs hs2) with
        | none => rw [hr2] at hpk; cases hpk
        | some hs3 =>
          rw [hr2] at hpk; dsimp only at hpk
          have ho03 : o = 0 ∨ o = 1 ∨ o = 2 ∨ o = 3 := by rcases ho4 with h | ⟨_, h⟩ <;> omega
          rcases ho03 with rfl | rfl | rfl | rfl
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.land a b) 0 || Nat.beq (Nat.land a b) full || mem1 (Nat.land a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr0
            have hkz := kz_cov (u := true) (z := nb 0 a b) (Nat.and_lt_two_pow ua hb.1) (Nat.and_lt_two_pow va hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_and, Nat.testBit_and, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.land a b).testBit _ ∧ _ = (Nat.land a b).testBit _
              rw [tb_land, tb_land]; exact ⟨rfl, rfl⟩)
            exact chk1 hs hs1 _ hkz hr0
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.lor a b) 0 || Nat.beq (Nat.lor a b) full || mem1 (Nat.lor a b) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr1
            have hkz := kz_cov (u := true) (z := nb 1 a b) (Nat.or_lt_two_pow ha.1 hb.1) (Nat.or_lt_two_pow ha.2.1 hb.2.1) (fun i j hi hj => by
              dsimp only; rw [Nat.testBit_or, Nat.testBit_or, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.lor a b).testBit _ ∧ _ = (Nat.lor a b).testBit _
              rw [tb_lor, tb_lor]; exact ⟨rfl, rfl⟩)
            exact chk1 hs1 hs2 _ hkz hr1
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor a (Nat.land a b)) 0 || Nat.beq (Nat.xor a (Nat.land a b)) full || mem1 (Nat.xor a (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hr2
            have hkz := kz_cov (u := true) (z := nb 2 a b) (@sub_land_lt ua ub _ ha.1) (@sub_land_lt va vb _ ha.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, ha_u i j hi hj, hb_u i j hi hj, ha_v i j hi hj, hb_v i j hi hj]
              change _ = (Nat.xor a (Nat.land a b)).testBit _ ∧ _ = (Nat.xor a (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs2 hs3 _ hkz hr2
          · have hns := not_skip_of hnot0 hnot1 hfresh
            change (Nat.beq (Nat.xor b (Nat.land a b)) 0 || Nat.beq (Nat.xor b (Nat.land a b)) full || mem1 (Nat.xor b (Nat.land a b)) s) = false at hns
            simp only [hns, Bool.false_eq_true, ↓reduceIte] at hpk
            have hkz := kz_cov (u := true) (z := nb 3 a b) (@sub_land_lt ub ua _ hb.1) (@sub_land_lt vb va _ hb.2.1) (fun i j hi hj => by
              rw [sub_land_tb, sub_land_tb, hb_u i j hi hj, ha_u i j hi hj, hb_v i j hi hj, ha_v i j hi hj]
              change _ = (Nat.xor b (Nat.land a b)).testBit _ ∧ _ = (Nat.xor b (Nat.land a b)).testBit _
              rw [tb_xor, tb_land, tb_xor, tb_land]
              exact ⟨by cases a.testBit t.mts[i] <;> cases b.testBit t.mts[i] <;> rfl, by cases a.testBit t.xts[j] <;> cases b.testBit t.xts[j] <;> rfl⟩)
            exact chk1 hs3 hs_out _ hkz hpk
theorem goBK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat}
    {a ua va kaM : Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ w ∈ ws, ∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
      (w.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
      KMaskCov u P Q kRest (pW ++ bW) ∧
      pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM w.1 w.2.1 w.2.2.1 w.2.2.2 kRest pW bW hs' = some hs_r := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ w hw; cases hw
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo w hw
    cases wsWs with
    | nil => cases hwsWs
    | cons b0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ x ∈ tl, WInv u P Q x := fun x hx => hws x (List.mem_cons_of_mem _ hx)
      have hsuf := suffOr_ok u P Q tl htl
      unfold goBK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        have hsf_cov : KMaskCov u P Q sf (tl.map Prod.fst) := by simp only [hst, List.headD_cons] at hsuf; exact hsuf
        have hkR := kmCov_lor hkP hsf_cov
        cases hpk_eq : pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 (Nat.lor prefK sf) prefWs tlWs hs with
        | none => rw [hpk_eq] at hgo; cases hgo
        | some hs1 =>
          rw [hpk_eq] at hgo; dsimp only at hgo
          rcases List.mem_cons.mp hw with rfl | hw
          · refine ⟨prefWs, tlWs, Nat.lor prefK sf, hs, hs1, ?_, ?_, hpk_eq⟩
            · rw [htlWs, List.map_cons]; exact List.perm_middle.symm
            · rw [htlWs]; exact hkR
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo'' : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s a ua va kaM (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by
              rw [hst]; exact hgo
            obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo'' w hw
            refine ⟨pW, bW, kRest, hs', hs_r, hp'.trans ?_, hk', hpk'⟩
            rw [List.map_cons]
            exact List.perm_middle.symm
theorem goAK_ok {u : Bool} {allM k rlen n0 n1 nl : Nat} {cuts : List (List CutV)} {kwms : List (List KwM)}
    {perms : List (List Nat)} {nx : List (List (List Nat))} {s : List Nat} {P Q : List Nat} :
    ∀ (ws : List (Nat × Nat × Nat × Nat)) (wsWs prefWs : List Nat) (prefK : Nat) (hs hs_out : List Nat),
    wsWs = ws.map Prod.fst →
    (∀ x ∈ ws, WInv u P Q x) → KMaskCov u P Q prefK prefWs →
    goAK u allM k rlen n0 n1 nl cuts kwms perms nx s prefWs ws wsWs (suffOr ws) prefK hs = some hs_out →
    ∀ x ∈ ws, ∀ y ∈ ws, x.1 ≠ y.1 →
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (x.1 :: y.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s x.1 x.2.1 x.2.2.1 x.2.2.2 y.1 y.2.1 y.2.2.1 y.2.2.2 kRest pW bW hs' = some hs_r) ∨
      (∃ (pW bW : List Nat) (kRest : Nat) (hs' hs_r : List Nat),
        (y.1 :: x.1 :: (pW ++ bW)).Perm (prefWs ++ ws.map Prod.fst) ∧
        KMaskCov u P Q kRest (pW ++ bW) ∧
        pairKill u allM k rlen n0 n1 nl cuts kwms perms nx s y.1 y.2.1 y.2.2.1 y.2.2.2 x.1 x.2.1 x.2.2.1 x.2.2.2 kRest pW bW hs' = some hs_r) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ _ _ _ _ _ _ x hx; cases hx
  | cons hd tl ih =>
    intro wsWs prefWs prefK hs hs_out hwsWs hws hkP hgo x hx y hy hxy
    cases wsWs with
    | nil => cases hwsWs
    | cons a0 tlWs =>
      have htlWs : tlWs = tl.map Prod.fst := (List.cons.inj hwsWs).2
      have hhd : WInv u P Q hd := hws hd (List.mem_cons_self ..)
      have htl : ∀ z ∈ tl, WInv u P Q z := fun z hz => hws z (List.mem_cons_of_mem _ hz)
      unfold goAK at hgo
      cases hst : suffOr tl with
      | nil =>
        have : ∀ l : List (Nat × Nat × Nat × Nat), suffOr l ≠ [] := fun l => by
          cases l with | nil => decide | cons hd tl => unfold suffOr; cases suffOr tl <;> exact List.cons_ne_nil _ _
        exact False.elim (this tl hst)
      | cons sf sfs =>
        have hsuf_eq : suffOr (hd :: tl) = (Nat.lor hd.2.2.2 sf) :: sf :: sfs := by
          unfold suffOr; rw [hst]
        rw [hsuf_eq] at hgo
        dsimp only at hgo
        cases hbk0 : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (sf :: sfs) prefK hs with
        | none => rw [hbk0] at hgo; cases hgo
        | some hs1 =>
          rw [hbk0] at hgo; dsimp only at hgo
          have hbk : goBK u allM k rlen n0 n1 nl cuts kwms perms nx s hd.1 hd.2.1 hd.2.2.1 hd.2.2.2 prefWs tl tlWs (suffOr tl) prefK hs = some hs1 := by
            rw [hst]; exact hbk0
          rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
          · exact absurd rfl hxy
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk y hy'
            refine Or.inl ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons x.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · obtain ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ := goBK_ok tl tlWs prefWs prefK hs hs1 htlWs htl hkP hbk x hx'
            refine Or.inr ⟨pW, bW, kRest, hs', hs_r, (List.Perm.cons y.1 hp').trans ?_, hk', hpk'⟩
            rw [List.map_cons]; exact List.perm_middle.symm
          · have hkP' : KMaskCov u P Q (Nat.lor prefK hd.2.2.2) (hd.1 :: prefWs) := by
              have hc := kmCov_lor (kmCov_single hhd) hkP
              rwa [show Nat.lor hd.2.2.2 prefK = Nat.lor prefK hd.2.2.2 from Nat.or_comm _ _] at hc
            have hgo' : goAK u allM k rlen n0 n1 nl cuts kwms perms nx s (hd.1 :: prefWs) tl tlWs (suffOr tl) (Nat.lor prefK hd.2.2.2) hs1 = some hs_out := by rw [hst]; exact hgo
            have res := ih tlWs (hd.1 :: prefWs) (Nat.lor prefK hd.2.2.2) hs1 hs_out htlWs htl hkP' hgo' x hx' y hy' hxy
            have hm : ((hd.1 :: prefWs) ++ tl.map Prod.fst).Perm (prefWs ++ (hd :: tl).map Prod.fst) := by
              rw [List.map_cons]; exact List.perm_middle.symm
            rcases res with ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩ | ⟨pW, bW, kRest, hs', hs_r, hp', hk', hpk'⟩
            · exact Or.inl ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
            · exact Or.inr ⟨pW, bW, kRest, hs', hs_r, hp'.trans hm, hk', hpk'⟩
theorem stStep {u R T E t k next s hs hs_out} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset)
    (h : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs = some hs_out) :
    Impossible u (W T) (k + 1) (s.map W).toFinset := by
  have b := baseOK_ok hB
  unfold stOK at h
  dsimp only at h
  cases hpre : asc s && !(mem1 T s)
  · simp only [hpre, Bool.not_false, ↓reduceIte] at h; cases h
  · simp only [hpre, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hpre
    obtain ⟨ha, hT⟩ := hpre
    obtain ⟨nd, ndW⟩ := asc_nodup ha
    have lt := (asc_ok ha).2
    have hTm : W T ∉ s.map W := by
      intro hm; obtain ⟨x, hx, e⟩ := List.mem_map.mp hm
      have := W_inj (lt x hx) b.1 e; subst this
      have : mem1 x s = true := List.any_eq_true.mpr ⟨x, hx, Nat.beq_refl x⟩
      rw [hT] at this; exact Bool.noConfusion this
    let winfo := s.map (mkWI u (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length)
      (mkRep t.xts.length t.mts.length) (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1)
      (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2)))
    have hfst : winfo.map Prod.fst = s := by
      rw [List.map_map]; exact (List.map_congr_left fun _ _ => rfl).trans (List.map_id s)
    have hwinfo : ∀ x ∈ winfo, WInv u t.mts t.xts x := by
      intro x hx
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
      exact wInv_mk u t.mts t.xts (lt w hw)
    apply enum_step ndW hTm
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
    have hgo' : goAK u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
        t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
        s [] winfo s (suffOr winfo) 0 hs = some hs_out := by rw [← allM_eq]; exact h
    have hpairs := goAK_ok winfo s [] 0 hs hs_out hfst.symm hwinfo (kmCov_zero u t.mts t.xts) hgo' xa hxa xc hxc hne_xc
    have runPair : ∀ {p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb},
        WInv u t.mts t.xts (p1, u1, v1, k1) → WInv u t.mts t.xts (p2, u2, v2, k2) →
        (p1 :: p2 :: (pW ++ bW)).Perm s →
        KMaskCov u t.mts t.xts kRest (pW ++ bW) →
        pairKill u (2 ^ (t.mts.length * t.xts.length) - 1) k (s.length - 2)
          t.cuts.length (t.cuts.length + t.kws.length) next.length (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next)
          s p1 u1 v1 k1 p2 u2 v2 k2 kRest pW bW hs' = some hs_r →
        allowed u o → W (nb o p1 p2) = bin d (W a) (W c) →
        ((pW ++ bW).length + (bl ja + bl jb) ≤ k) →
        Impossible u (W T) k (kidW (pW ++ bW) p1 p2 (nb o p1 p2) ja jb).toFinset := by
      intro p1 p2 u1 v1 k1 u2 v2 k2 pW bW kRest hs' hs_r o ja jb hp1 hp2 hperm hkR hpk ho4 hW hfit
      exact pairKill_ok ht hn ndW lt ho4 hperm hfit hp1 hp2 hkR (hW ▸ fresh) (hW ▸ hprop.1) (hW ▸ hprop.2) hpk
    rw [Nat.add_sub_cancel]
    rcases hpairs with ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩ | ⟨pW, bW, kRest, hs', hs_r, hperm, hkR, hpk⟩
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e1 := (hperm.map W).erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl ka + bl kb) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have r := runPair (exa ▸ hwinfo xa hxa) (exc ▸ hwinfo xc hxc) hperm hkR hpk hd (W_nb d a c) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) a c (nb d a c) ka kb).toFinset := by
        unfold childTwo kidW; rw [W_nb]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff]
      rw [e]; exact r
    · rw [hfst, List.nil_append, exa, exc] at hperm
      rw [exa, exc] at hpk
      have rp : (((s.map W).erase (W a)).erase (W c)).Perm ((pW ++ bW).map W) := by
        have e := ((List.Perm.swap _ _ _).trans hperm).map W
        have e1 := e.erase (W a); simp only [List.map_cons, List.erase_cons_head] at e1
        have e2 := e1.erase (W c); simp only [List.erase_cons_head] at e2; exact e2.symm
      have lenr : (((s.map W).erase (W a)).erase (W c)).length = (pW ++ bW).length := by rw [rp.length_eq, List.length_map]
      have fits : (pW ++ bW).length + (bl kb + bl ka) ≤ k := by
        have h := hlen; unfold childTwo at h
        cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.length_cons, lenr] at h <;> simp only [bl, Bool.cond_true, Bool.cond_false] <;> omega
      have hfl := flip_flip hd
      have r := runPair (exc ▸ hwinfo xc hxc) (exa ▸ hwinfo xa hxa) hperm hkR hpk hfl.1 (by rw [W_nb]; exact (bin_flip hd _ _).symm) fits
      have e : (childTwo (s.map W) (W a) (W c) d ka kb).toFinset = (kidW (pW ++ bW) c a (nb (flipOp d) c a) kb ka).toFinset := by
        unfold childTwo kidW; rw [W_nb, bin_flip hd]; ext v; cases ka <;> cases kb <;> simp only [kept, Bool.false_eq_true, ite_true, ite_false, List.toFinset_cons, Finset.mem_insert, List.mem_toFinset, rp.mem_iff, or_left_comm]
      rw [e]; exact r
theorem levelLoop_ok {u R T E t k next} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hn : ∀ sx ∈ next, Impossible u (W T) k (sx.map W).toFinset) :
    ∀ (Ws : List (List Nat)) (hs : List Nat),
    levelLoop u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
      (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
      (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
      (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) Ws hs = true →
    LevelN u T (k + 1) Ws
  | [], _, _, _, h => by cases h
  | s :: ss, hs, hl, st, hst => by
    unfold levelLoop at hl
    cases h1 : stOK u T k t.cuts.length (t.cuts.length + t.kws.length) next.length
        (Nat.sub (Nat.pow 2 t.xts.length) 1) (Nat.pow 2 t.xts.length) (mkRep t.xts.length t.mts.length)
        (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) (t.mts.map (Nat.pow 2)) (t.xts.map (Nat.pow 2))
        (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) t.perms (toC16 next) s hs with
    | none => rw [h1] at hl; cases hl
    | some hs' =>
      rw [h1] at hl; dsimp only at hl
      rcases List.mem_cons.mp hst with rfl | hst
      · exact stStep hB ht hn h1
      · exact levelLoop_ok hB ht hn ss hs' hl st hst
def cfgChk (t : Tabs) (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) : Bool :=
  Nat.beq n0 t.cuts.length && Nat.beq n1 (Nat.add t.cuts.length t.kws.length) &&
  Nat.beq M t.mts.length && Nat.beq N t.xts.length &&
  Nat.beq pow2N (Nat.pow 2 t.xts.length) &&
  Nat.beq blkM (Nat.sub (Nat.pow 2 t.xts.length) 1) &&
  Nat.beq repM (mkRep t.xts.length t.mts.length) &&
  Nat.beq allM (Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1) &&
  (PM == t.mts.map (Nat.pow 2)) && (QM == t.xts.map (Nat.pow 2))
def DagCfg (u : Bool) (R : List Nat) (T : Nat) (E : List (Nat × Nat × Nat)) (t : Tabs)
    (n0 n1 blkM M N pow2N repM allM : Nat) (PM QM : List Nat) (cuts : List (List CutV)) (kwms : List (List KwM)) : Prop :=
  baseOK T R E = true ∧ TabsP u R T t ∧
  n0 = t.cuts.length ∧ n1 = t.cuts.length + t.kws.length ∧
  M = t.mts.length ∧ N = t.xts.length ∧
  pow2N = Nat.pow 2 t.xts.length ∧
  blkM = Nat.sub (Nat.pow 2 t.xts.length) 1 ∧
  repM = mkRep t.xts.length t.mts.length ∧
  allM = Nat.sub (Nat.pow 2 (Nat.mul t.mts.length t.xts.length)) 1 ∧
  PM = t.mts.map (Nat.pow 2) ∧ QM = t.xts.map (Nat.pow 2) ∧
  cuts = toC16 t.cuts ∧ kwms = toC16 (t.kws.map mkKwM)
theorem mkDagCfg {u R T E t n0 n1 blkM M N pow2N repM allM PM QM} (hB : baseOK T R E = true) (ht : TabsP u R T t)
    (hc : cfgChk t n0 n1 blkM M N pow2N repM allM PM QM = true) :
    DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM (toC16 t.cuts) (toC16 (t.kws.map mkKwM)) := by
  simp only [cfgChk, Bool.and_eq_true, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, hM⟩, hN⟩, hpow⟩, hblk⟩, hrep⟩, hall⟩, hPM⟩, hQM⟩ := hc
  exact ⟨hB, ht, Nat.eq_of_beq_eq_true h0, Nat.eq_of_beq_eq_true h1,
    Nat.eq_of_beq_eq_true hM, Nat.eq_of_beq_eq_true hN, Nat.eq_of_beq_eq_true hpow,
    Nat.eq_of_beq_eq_true hblk, Nat.eq_of_beq_eq_true hrep, Nat.eq_of_beq_eq_true hall,
    hPM, hQM, rfl, rfl⟩
theorem levelStep_fast {u R T E t k next Wpart n0 n1 nl blkM M N pow2N repM allM PM QM cuts kwms nx}
    (hs : List Nat) (hC : DagCfg u R T E t n0 n1 blkM M N pow2N repM allM PM QM cuts kwms)
    (hI : LevelN u T k next) (hnl : nl = next.length) (hnx : nx = toC16 next)
    (h : levelLoop u T k n0 n1 nl blkM pow2N repM allM PM QM cuts kwms t.perms nx Wpart hs = true) :
    LevelN u T (k + 1) Wpart := by
  obtain ⟨hB, ht, e0, e1, _eM, _eN, epow, eblk, erep, eall, ePM, eQM, ecuts, ekwms⟩ := hC
  subst e0 e1 epow eblk erep eall ePM eQM ecuts ekwms hnl hnx
  exact levelLoop_ok hB ht hI Wpart hs h
def get16D (cs : List (List Nat)) (i : Nat) : Nat :=
  match get16 cs i with | some v => v | none => 0
def unpack16 : List Nat → List Nat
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
    Nat.mod w12 16 :: Nat.mod w13 16 :: Nat.mod w14 16 :: w15 :: unpack16 ws
def pushRep (v : Nat) : Nat → List Nat → List Nat
  | 0, acc => acc
  | n + 1, acc => pushRep v n (v :: acc)
def rdNib (pal : List (List Nat)) (prev : Nat) : Nat → List Nat → List Nat → List Nat
  | 0, _, acc => acc.reverse
  | _ + 1, [], acc => acc.reverse
  | n + 1, b :: bs, acc =>
    if Nat.blt b 11 then
      let h := get16D pal b
      rdNib pal h n bs (h :: acc)
    else if Nat.blt b 14 then
      match bs with
      | x :: rest =>
        let h := get16D pal (Nat.add 11 (Nat.add (Nat.mul 16 (Nat.sub b 11)) x))
        rdNib pal h n rest (h :: acc)
      | [] => acc.reverse
    else if Nat.beq b 14 then
      match bs with
      | r :: rest =>
        if Nat.beq r 15 then
          match rest with
          | r0 :: r1 :: rest2 =>
            rdNib pal prev n rest2 (pushRep prev (Nat.add 17 (Nat.add r0 (Nat.mul 16 r1))) acc)
          | _ => acc.reverse
        else rdNib pal prev n rest (pushRep prev (Nat.add r 2) acc)
      | [] => acc.reverse
    else
      match bs with
      | a :: rest =>
        if Nat.blt a 13 then
          match rest with
          | b2 :: rest2 =>
            let h := get16D pal (Nat.add 59 (Nat.add (Nat.mul 16 a) b2))
            rdNib pal h n rest2 (h :: acc)
          | [] => acc.reverse
        else if Nat.beq a 13 then
          match rest with
          | n0 :: n1 :: n2 :: rest2 =>
            let h := Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else if Nat.beq a 14 then
          match rest with
          | n0 :: n1 :: n2 :: n3 :: rest2 =>
            let h := Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
        else
          match rest with
          | n0 :: n1 :: n2 :: n3 :: n4 :: n5 :: rest2 =>
            let h := Nat.add n5 (Nat.mul 16 (Nat.add n4 (Nat.mul 16 (Nat.add n3 (Nat.mul 16 (Nat.add n2 (Nat.mul 16 (Nat.add n1 (Nat.mul 16 n0)))))))))
            rdNib pal h n rest2 (h :: acc)
          | _ => acc.reverse
      | [] => acc.reverse
def decHints (pal : List (List Nat)) (tokens : Nat) (ws : List Nat) : List Nat :=
  rdNib pal 0 tokens (unpack16 ws) []
def fOf (T : Nat) (x : Fin 6 → Bool) : Bool := T.testBit (PEqualNP.MetaComplexity.tableIndex x)
def theInputs : List Sig := rootsW [0, 1, 2, 3, 4, 5]
def sample (r : Row) (i : Fin 6) : Bool := bit r (theInputs.getD i.val zero)
theorem theList : List.ofFn (fun i : Fin 6 => theInputs.getD i.val zero) = theInputs := rfl
theorem sampled (r : Row) : List.ofFn (sample r) = theInputs.map (bit r) := by rw [← theList, List.map_ofFn]; rfl
theorem ti_row : ∀ p : Fin 64, PEqualNP.MetaComplexity.tableIndex (fun i : Fin 6 => (p : Nat).testBit i) = p := by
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
theorem sample_eq (r : Row) (i : Fin 6) : sample r i = r.val.testBit i.val := by
  match i with
  | ⟨0, _⟩ => exact (bit_W r (xN 0)).trans (xN_tb 0 r)
  | ⟨1, _⟩ => exact (bit_W r (xN 1)).trans (xN_tb 1 r)
  | ⟨2, _⟩ => exact (bit_W r (xN 2)).trans (xN_tb 2 r)
  | ⟨3, _⟩ => exact (bit_W r (xN 3)).trans (xN_tb 3 r)
  | ⟨4, _⟩ => exact (bit_W r (xN 4)).trans (xN_tb 4 r)
  | ⟨5, _⟩ => exact (bit_W r (xN 5)).trans (xN_tb 5 r)
theorem sample_ti (r : Row) : PEqualNP.MetaComplexity.tableIndex (sample r) = r.val := by
  have he : sample r = fun i : Fin 6 => r.val.testBit i.val := funext (sample_eq r)
  rw [he]; exact ti_row r
theorem theTable (T : Nat) : ∀ r : Row, bit r (W T) = fOf T (sample r) := by
  intro r; rw [bit_W]; simp only [fOf, sample_ti]
theorem theEval (C : Circuit) (h : PEqualNP.MetaComplexity.FanInTwo C) (i : Nat) (r : Row) :
    bit r ((execute C.gates theInputs).getD i zero) = (C.wires (List.ofFn (sample r))).getD i false := by
  rw [← b_read, execute_bits _ _ _ (fun g hg => (h g hg).1), sampled]; rfl
def pack6 (b0 b1 b2 b3 b4 b5 : Bool) : Row :=
  ⟨((bif b0 then 1 else 0) + (bif b1 then 2 else 0) + (bif b2 then 4 else 0) +
    (bif b3 then 8 else 0) + (bif b4 then 16 else 0) + (bif b5 then 32 else 0)) % 64, Nat.mod_lt _ (by decide)⟩
theorem sample_pack6 (b0 b1 b2 b3 b4 b5 : Bool) (i : Fin 6) :
    sample (pack6 b0 b1 b2 b3 b4 b5) i =
      (match i with | ⟨0, _⟩ => b0 | ⟨1, _⟩ => b1 | ⟨2, _⟩ => b2 | ⟨3, _⟩ => b3 | ⟨4, _⟩ => b4 | ⟨5, _⟩ => b5) := by
  rw [sample_eq]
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
theorem sample_surj (x : Fin 6 → Bool) :
    sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)) = x := by
  funext i; rw [sample_pack6]
  match i with
  | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl | ⟨5, _⟩ => rfl
theorem witOK_sound {C : Circuit} {T : Nat} (h : PEqualNP.MetaComplexity.FanInTwo C)
    (heq : ((execute C.gates theInputs).getD C.output zero == W T) = true) :
    ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x := by
  have heq' : (execute C.gates theInputs).getD C.output zero = W T := eq_of_beq heq
  intro x
  rw [← sample_surj x]
  change (C.wires (List.ofFn (sample (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5))))).getD C.output false = _
  rw [← theEval C h C.output (pack6 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)), heq', theTable]
theorem gate_mono (g : Gate) (hg : g.op = GateOp.and ∨ g.op = GateOp.or) (a b : List Bool)
    (hle : ∀ i, a.getD i false = true → b.getD i false = true) :
    g.op.eval (g.inputs.map fun i => a.getD i false) = true →
    g.op.eval (g.inputs.map fun i => b.getD i false) = true := by
  rcases hg with h | h <;> rw [h]
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id_eq]; rintro h1 _ ⟨i, hi, rfl⟩; exact hle i (h1 _ ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id_eq]; rintro ⟨_, ⟨i, hi, rfl⟩, h1⟩; exact ⟨_, ⟨i, hi, rfl⟩, hle i h1⟩
theorem wires_mono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or)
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
      exact gate_mono g (hgs g (List.mem_cons_self ..)) a b hle hj
private lemma mono_ops (gs : List Gate)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hno : ∀ g ∈ gs, isNot g = false) :
    ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or := by
  intro g hg
  rcases (legal g hg).1 with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · simp only [Set.mem_singleton_iff] at h
    have := hno g hg
    simp only [isNot, h, Bool.true_eq_false] at this
private lemma foldl_split_not (gs : List Gate) (h : gs.countP isNot = 1) :
    ∃ pre g post, gs = pre ++ g :: post ∧ isNot g = true ∧
      (∀ x ∈ pre, isNot x = false) ∧ (∀ x ∈ post, isNot x = false) := by
  induction gs with
  | nil => simp only [List.countP_nil] at h; exact absurd h (by decide)
  | cons g gs ih =>
    rw [List.countP_cons] at h
    cases hg : isNot g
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
      have hz0 : gs.countP isNot = 0 := by omega
      rw [List.countP_eq_zero] at hz0
      cases hqx : isNot x
      · rfl
      · exact absurd hqx (hz0 x hx)
private lemma wires_len (gs : List Gate) (a : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun j => w.getD j false)]) a).length = a.length + gs.length := by
  induction gs generalizing a with
  | nil => exact Nat.add_zero _
  | cons g gs ih => simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
private lemma le_inputs (p q : Nat) (hle : p &&& q = p) :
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
private lemma le_step_eq {wa wb : List Bool} {va vb : Bool} (hlen : wa.length = wb.length)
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
private lemma not_eval_anti (g : Gate) (hg : g.op = GateOp.not) {wa wb : List Bool}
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
private lemma countP_split (gs : List Gate) :
    gs.countP isNot + gs.countP (fun q => !isNot q) = gs.length := by
  induction gs with
  | nil => exact rfl
  | cons g gs ih =>
    rw [List.countP_cons, List.countP_cons]
    cases isNot g <;> simp only [Bool.false_eq_true, Bool.not_false, Bool.not_true, ite_true, ite_false, List.length_cons] <;> omega
def nm2OK (T p0 p1 p2 p3 : Nat) : Bool :=
  Nat.blt p0 64 && Nat.blt p1 64 && Nat.blt p2 64 && Nat.blt p3 64 &&
  Nat.beq (Nat.land p0 p1) p0 && Nat.beq (Nat.land p1 p2) p1 && Nat.beq (Nat.land p2 p3) p2 &&
  T.testBit p0 && !(T.testBit p1) && T.testBit p2 && !(T.testBit p3)

def LiveM (T : Sig) : Nat → Nat → Nat → Finset Sig → Prop
  | 0, _, _, S => S = {T} ∧ proper T
  | n + 1, k, m, S => (S = {T} ∧ proper T) ∨
      (∃ (U : Finset Sig) (a b : Sig) (d : Nat), d < 2 ∧ 0 < k ∧ S = insert a (insert b U) ∧ proper a ∧ proper b ∧
        a ≠ b ∧ bin d a b ∉ insert a (insert b U) ∧ LiveM T n (k - 1) m (insert (bin d a b) U)) ∨
      (∃ (U : Finset Sig) (a : Sig), 0 < m ∧ S = insert a U ∧ proper a ∧ neg a ∉ insert a U ∧
        LiveM T n k (m - 1) (insert (neg a) U))
theorem LiveM.ind {T : Sig} {motive : Nat → Nat → Finset Sig → Prop}
    (stop : ∀ k m, proper T → motive k m {T})
    (two : ∀ {k m U a b d}, d < 2 → 0 < k → proper a → proper b → a ≠ b → bin d a b ∉ insert a (insert b U) →
      motive (k - 1) m (insert (bin d a b) U) → motive k m (insert a (insert b U)))
    (one : ∀ {k m U a}, 0 < m → proper a → neg a ∉ insert a U → motive k (m - 1) (insert (neg a) U) →
      motive k m (insert a U)) :
    ∀ {n k m S}, LiveM T n k m S → motive k m S := by
  intro n
  induction n with
  | zero => intro k m S h; obtain ⟨rfl, hp⟩ := h; exact stop k m hp
  | succ n ih =>
    intro k m S h
    rcases h with ⟨rfl, hp⟩ | ⟨U, a, b, d, hd, hk, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm, rfl, ha, hf, t⟩
    · exact stop k m hp
    · exact two hd hk ha hb hab hf (ih t)
    · exact one hm ha hf (ih t)
theorem LiveM.stop' {T : Sig} (n k m : Nat) (hp : proper T) : LiveM T n k m {T} := by
  cases n
  · exact ⟨rfl, hp⟩
  · exact Or.inl ⟨rfl, hp⟩
theorem LiveM.two' {T : Sig} {n k m U a b d} (hd : d < 2) (ha : proper a) (hb : proper b) (hab : a ≠ b)
    (hf : bin d a b ∉ insert a (insert b U)) (t : LiveM T n k m (insert (bin d a b) U)) :
    LiveM T (n + 1) (k + 1) m (insert a (insert b U)) :=
  Or.inr (Or.inl ⟨U, a, b, d, hd, Nat.succ_pos _, rfl, ha, hb, hab, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.one' {T : Sig} {n k m U a} (ha : proper a) (hf : neg a ∉ insert a U)
    (t : LiveM T n k m (insert (neg a) U)) : LiveM T (n + 1) k (m + 1) (insert a U) :=
  Or.inr (Or.inr ⟨U, a, Nat.succ_pos _, rfl, ha, hf, by simpa only [Nat.add_sub_cancel] using t⟩)
theorem LiveM.mono {T : Sig} : ∀ {n k m S}, LiveM T n k m S → ∀ {k' m'}, k ≤ k' → m ≤ m' → LiveM T n k' m' S := by
  intro n
  induction n with
  | zero => intro k m S h k' m' _ _; exact h
  | succ n ih =>
    intro k m S h k' m' hk hm
    rcases h with h | ⟨U, a, b, d, hd, hk0, rfl, ha, hb, hab, hf, t⟩ | ⟨U, a, hm0, rfl, ha, hf, t⟩
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨U, a, b, d, hd, by omega, rfl, ha, hb, hab, hf, ih t (by omega) hm⟩)
    · exact Or.inr (Or.inr ⟨U, a, by omega, rfl, ha, hf, ih t hk (by omega)⟩)
theorem LiveM.proper_mem {T : Sig} {n k m S} (h : LiveM T n k m S) : ∀ x ∈ S, proper x := by
  refine LiveM.ind (motive := fun _ _ S => ∀ x ∈ S, proper x) ?_ ?_ ?_ h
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
theorem LiveM.size {T : Sig} {n k m S} (h : LiveM T n k m S) : S.card ≤ k + 1 := by
  refine LiveM.ind (motive := fun k _ S => S.card ≤ k + 1) ?_ ?_ ?_ h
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
theorem LiveM.diff {T : Sig} {n k m S} (h : LiveM T n k m S) :
    ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a := by
  refine LiveM.ind (motive := fun _ _ S => ∀ r s : Row, bit r T ≠ bit s T → ∃ a ∈ S, bit r a ≠ bit s a) ?_ ?_ ?_ h
  · intro _ _ _ r s hd; exact ⟨T, Finset.mem_singleton_self _, hd⟩
  · intro k m U a b d _ _ _ _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · by_cases ea : bit r a = bit s a
      · refine ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), fun eb => hne ?_⟩
        rw [bit_bin, bit_bin, ea, eb]
      · exact ⟨a, Finset.mem_insert_self _ _, ea⟩
    · exact ⟨v, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), hne⟩
  · intro k m U a _ _ _ ih r s hd
    obtain ⟨v, hv, hne⟩ := ih r s hd
    rcases Finset.mem_insert.mp hv with rfl | hv
    · refine ⟨a, Finset.mem_insert_self _ _, fun e => hne ?_⟩
      rw [bit_neg, bit_neg, e]
    · exact ⟨v, Finset.mem_insert_of_mem hv, hne⟩
def LeS (S : Finset Sig) (r s : Row) : Prop := ∀ e ∈ S, bit r e = true → bit s e = true
theorem LeS_two {U : Finset Sig} {a b : Sig} {d : Nat} (hd : d < 2) {r s : Row}
    (h : LeS (insert a (insert b U)) r s) : LeS (insert (bin d a b) U) r s := by
  intro e he hr
  rcases Finset.mem_insert.mp he with rfl | he
  · have ha := h a (Finset.mem_insert_self _ _)
    have hb := h b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    rw [bit_bin] at hr ⊢
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl
    · simp only [ite_true, Bool.and_eq_true] at hr ⊢; exact ⟨ha hr.1, hb hr.2⟩
    · simp only [Nat.reduceEqDiff, ite_false, ite_true, Bool.or_eq_true] at hr ⊢
      exact hr.imp ha hb
  · exact h e (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)) hr
theorem LiveM.markov {T : Sig} {n k m S} (h : LiveM T n k m S) :
    (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False) := by
  refine LiveM.ind (motive := fun _ m S => (m = 0 → ∀ r s, LeS S r s → bit r T = true → bit s T = true) ∧
    (m ≤ 1 → ∀ r1 r2 r3 r4, LeS S r1 r2 → LeS S r2 r3 → LeS S r3 r4 →
      bit r1 T = true → bit r2 T = false → bit r3 T = true → bit r4 T = false → False)) ?_ ?_ ?_ h
  · intro _ _ _
    refine ⟨fun _ r s hl hr => hl T (Finset.mem_singleton_self _) hr, ?_⟩
    intro _ r1 r2 _ _ h12 _ _ t1 t2 _ _
    rw [h12 T (Finset.mem_singleton_self _) t1] at t2; exact Bool.noConfusion t2
  · intro k m U a b d hd _ _ _ _ _ ih
    exact ⟨fun hm r s hl => ih.1 hm r s (LeS_two hd hl),
      fun hm r1 r2 r3 r4 h12 h23 h34 => ih.2 hm r1 r2 r3 r4 (LeS_two hd h12) (LeS_two hd h23) (LeS_two hd h34)⟩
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
        · rw [bit_neg, e2]; rfl
        · exact sub h12 e he hr
      have := mono r1 r2 l t1; rw [t2] at this; exact Bool.noConfusion this
    · have e3 : bit r3 a = true := ha h23 e2
      have l : LeS (insert (neg a) U) r3 r4 := by
        intro e he hr
        rcases Finset.mem_insert.mp he with rfl | he
        · rw [bit_neg, e3] at hr; exact Bool.noConfusion hr
        · exact sub h34 e he hr
      have := mono r3 r4 l t3; rw [t4] at this; exact Bool.noConfusion this

noncomputable def fmass (f : Row → Row) (S : Finset Sig) : Nat := ∑ s ∈ S, cost (restrictRows f (observe s))
theorem fmass_insert_le (f : Row → Row) (x : Sig) (V : Finset Sig) :
    fmass f (insert x V) ≤ cost (restrictRows f (observe x)) + fmass f V := by
  classical
  by_cases hx : x ∈ V
  · rw [Finset.insert_eq_of_mem hx]; omega
  · unfold fmass; rw [Finset.sum_insert hx]
theorem fmass_insert (f : Row → Row) {x : Sig} {V : Finset Sig} (hx : x ∉ V) :
    fmass f (insert x V) = cost (restrictRows f (observe x)) + fmass f V := by
  classical
  unfold fmass; rw [Finset.sum_insert hx]
theorem restrict_obs_neg (f : Row → Row) (a : Sig) :
    restrictRows f (observe (neg a)) = inv (restrictRows f (observe a)) := by
  rw [obs_neg]; rfl
theorem LiveM.contract {T : Sig} {n k m S} (h : LiveM T n k m S) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe T))) :
    ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k := by
  refine LiveM.ind (motive := fun k _ S => ∀ {roots : List (Wire Row)} {p bank}, Reach true roots p bank →
      (∀ s ∈ S, Available true bank (restrictRows f (observe s))) →
      ∃ q next, Reach true roots q next ∧ Available true next (restrictRows f (observe T)) ∧ q + fmass f S ≤ p + k) ?_ ?_ ?_ h
  · intro k _ _ roots p bank hp hs
    refine ⟨p, bank, hp, hs T (Finset.mem_singleton_self _), ?_⟩
    unfold fmass; rw [Finset.sum_singleton]; simp only [cost, nc, ite_false]; omega
  · intro k m U a b d hd hk _ _ _ hf ih roots p bank hp hs
    have ha := hs a (Finset.mem_insert_self _ _)
    have hb := hs b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
    obtain ⟨q1, n1, r1, hz, inc, le1⟩ := extend_comb roots d (Or.inl hd) hp ha hb
    rw [← restrict_comb, ← obs_bin] at hz le1
    have hs' : ∀ s ∈ insert (bin d a b) U, Available true n1 (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · exact hz
      · exact inc _ (hs s (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm)))
    obtain ⟨q, nx, r2, hT, le2⟩ := ih r1 hs'
    have hu : bin d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [fmass_insert f hu] at le2
    have m1 := fmass_insert_le f a (insert b U)
    have m2 := fmass_insert_le f b U
    exact ⟨q, nx, r2, hT, by omega⟩
  · intro k m U a _ _ hf ih roots p bank hp hs
    have hs' : ∀ s ∈ insert (neg a) U, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · rw [restrict_obs_neg]; exact avail_inv rfl (hs a (Finset.mem_insert_self _ _))
      · exact hs s (Finset.mem_insert_of_mem hm)
    obtain ⟨q, nx, r2, hT, le2⟩ := ih hp hs'
    have hu : neg a ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [fmass_insert f hu, restrict_obs_neg, cost_inv] at le2
    have m1 := fmass_insert_le f a U
    exact ⟨q, nx, r2, hT, by omega⟩

def rawOK (T Tp : Nat) : Bool := Nat.blt T (2 ^ 64) && (Nat.beq T Tp || Nat.beq T (Nat.xor Tp full))
theorem W_xor_full {x : Nat} : W (Nat.xor x full) = neg (W x) := by
  apply bit_ext; intro r; rw [bit_neg, bit_W, bit_W, tb_xor]
  have hfr : full.testBit r.val = true := by have := r.isLt; revert r; decide +kernel
  rw [hfr]; cases x.testBit r.val <;> rfl
theorem rawOK_W {T Tp : Nat} (h : rawOK T Tp = true) : W T = W Tp ∨ W T = neg (W Tp) := by
  simp only [rawOK, Bool.and_eq_true, Bool.or_eq_true] at h
  rcases h.2 with e | e
  · exact Or.inl (by rw [Nat.eq_of_beq_eq_true e])
  · exact Or.inr (by rw [Nat.eq_of_beq_eq_true e, W_xor_full])
theorem avail_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row) {bank : List (Wire Row)}
    (ha : Available true bank (restrictRows f (observe (W T)))) : Available true bank (restrictRows f (observe (W Tp))) := by
  rcases rawOK_W h with e | e
  · rwa [← e]
  · rw [e, restrict_obs_neg] at ha
    have := avail_inv rfl ha; rwa [inv_inv'] at this
theorem nc_raw {T Tp : Nat} (h : rawOK T Tp = true) (f : Row → Row)
    (nc : ¬Constant (restrictRows f (observe (W Tp)))) : ¬Constant (restrictRows f (observe (W T))) := by
  rcases rawOK_W h with e | e
  · rwa [e]
  · rw [e, restrict_obs_neg]; intro hc; exact nc (inv_inv' (restrictRows f (observe (W Tp))) ▸ inv_constant hc)

def cutState (k : Nat) (l : List Nat) (c : CutV) : Bool :=
  match cutRest true c.1 c.2.2.2 l 0 with
  | none => false
  | some s0 => Nat.blt (Nat.add k c.2.2.1) (Nat.add c.2.1 s0)
theorem fmass_list (f : Row → Row) {l : List Nat} (nd : (l.map W).Nodup) :
    fmass f (l.map W).toFinset = mass (l.map (RF f)) := by
  classical
  unfold fmass mass
  rw [List.sum_toFinset _ nd, List.map_map, List.map_map]
  rfl
theorem stateCut {R : List Nat} {T Tp k : Nat} {l : List Nat} {c : CutV} (hc : CutP true R Tp c) (hr : rawOK T Tp = true)
    (nd : (l.map W).Nodup) (h : cutState k l c = true) : ∀ n m, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n m run
  obtain ⟨f, roots, bank, dom, nc, hreach, hP, lo⟩ := hc
  unfold cutState at h
  cases hr0 : cutRest true c.1 c.2.2.2 l 0 with
  | none => rw [hr0] at h; exact Bool.noConfusion h
  | some s0 =>
    rw [hr0] at h
    simp only [Nat.blt_eq, Nat.add_eq] at h
    obtain ⟨h1, hs0⟩ := cutRest_ok dom hP l 0 s0 hr0
    have hs : ∀ s ∈ (l.map W).toFinset, Available true bank (restrictRows f (observe s)) := by
      intro s hm
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      exact h1 x hx
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract f (nc_raw hr f nc) hreach hs
    have hb := lo q nx r2 (avail_raw hr f hT)
    rw [fmass_list f nd] at le2
    have := sumc_ok dom l
    omega

def tbP (w r : Nat) : Bool := tbMask w (Nat.pow 2 r)
theorem tbP_eq (w r : Nat) : tbP w r = w.testBit r := tbMask_pow2 w r
def pairK (T m p q : Nat) (l : List Nat) : Bool :=
  Nat.blt p 64 && Nat.blt q 64 && tbP T p && !(tbP T q) &&
  l.all (fun e => bif Nat.beq m 0 then (!(tbP e p) || tbP e q) else (tbP e p == tbP e q))
theorem pairK_ok {T k m p q : Nat} {l : List Nat} (h : pairK T m p q l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [pairK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq] at h
  obtain ⟨⟨⟨⟨hp, hq⟩, tp⟩, tq⟩, hl⟩ := h
  let r : Row := ⟨p, hp⟩
  let s : Row := ⟨q, hq⟩
  have tr : bit r (W T) = true := (bit_W r T).trans tp
  have ts : bit s (W T) = false := (bit_W s T).trans tq
  cases hm : Nat.beq m 0
  · obtain ⟨v, hv, hne⟩ := run.diff r s (by rw [tr, ts]; exact Bool.noConfusion)
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    have c := hl x hx
    simp only [hm, Bool.cond_false, beq_iff_eq] at c
    exact hne (by rw [bit_W, bit_W]; exact c)
  · have lr : LeS (l.map W).toFinset r s := by
      intro e he hre
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
      have c := hl x hx
      simp only [hm, Bool.cond_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rw [bit_W] at hre ⊢
      rcases c with c | c
      · change x.testBit p = true at hre; rw [c] at hre; exact Bool.noConfusion hre
      · exact c
    have := (run.markov).1 (Nat.eq_of_beq_eq_true hm) r s lr tr
    rw [ts] at this; exact Bool.noConfusion this
def chainK (T m c : Nat) (l : List Nat) : Bool :=
  let r1 := c % 64
  let r2 := c / 64 % 64
  let r3 := c / 4096 % 64
  let r4 := c / 262144 % 64
  Nat.ble m 1 && tbP T r1 && !(tbP T r2) && tbP T r3 && !(tbP T r4) &&
  l.all (fun e => (!(tbP e r1) || tbP e r2) && (!(tbP e r2) || tbP e r3) && (!(tbP e r3) || tbP e r4))
theorem chainK_ok {T k m c : Nat} {l : List Nat} (h : chainK T m c l = true) :
    ∀ n, ¬LiveM (W T) n k m (l.map W).toFinset := by
  intro n run
  simp only [chainK, Bool.and_eq_true, Nat.ble_eq, Bool.not_eq_true', List.all_eq_true, tbP_eq, Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨hm, t1⟩, t2⟩, t3⟩, t4⟩, hl⟩ := h
  have l64 : ∀ x, x % 64 < 64 := fun x => Nat.mod_lt _ (by omega)
  let r1 : Row := ⟨c % 64, l64 _⟩
  let r2 : Row := ⟨c / 64 % 64, l64 _⟩
  let r3 : Row := ⟨c / 4096 % 64, l64 _⟩
  let r4 : Row := ⟨c / 262144 % 64, l64 _⟩
  have le : ∀ (i j : Row), (∀ x ∈ l, x.testBit i.val = true → x.testBit j.val = true) → LeS (l.map W).toFinset i j := by
    intro i j hij e he hre
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp he)
    rw [bit_W] at hre ⊢; exact hij x hx hre
  have imp : ∀ {a b : Bool}, (a = false ∨ b = true) → a = true → b = true := by
    intro a b h ha; rcases h with h | h
    · rw [ha] at h; exact Bool.noConfusion h
    · exact h
  exact (run.markov).2 hm r1 r2 r3 r4
    (le r1 r2 fun x hx => imp (hl x hx).1.1) (le r2 r3 fun x hx => imp (hl x hx).1.2) (le r3 r4 fun x hx => imp (hl x hx).2)
    ((bit_W _ _).trans t1) ((bit_W _ _).trans t2) ((bit_W _ _).trans t3) ((bit_W _ _).trans t4)

def delN (w : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => bif Nat.beq x w then xs else x :: delN w xs
def twoKids (s : List Nat) (k m a b : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  [0, 1].flatMap fun o =>
    let z := nb o a b
    bif Nat.beq z 0 || Nat.beq z full || mem1 z s then [] else
    [true, false].flatMap fun ka => [true, false].map fun kb => (z :: kept ka a (kept kb b rest), k - 1, m)
def notKids (s : List Nat) (k m a : Nat) (rest : List Nat) : List (List Nat × Nat × Nat) :=
  let z := Nat.xor a full
  bif mem1 z s then [] else
  [true, false].map fun ka => (z :: kept ka a rest, k, m - 1)
def kidsOf (s : List Nat) (k m : Nat) : List (List Nat × Nat × Nat) :=
  (bif Nat.blt 0 k then s.flatMap (fun a => s.flatMap (fun b =>
      bif Nat.blt a b then twoKids s k m a b (delN b (delN a s)) else [])) else []) ++
  (bif Nat.blt 0 m then s.flatMap (fun a => notKids s k m a (delN a s)) else [])
abbrev EntM := List Nat × Nat × Nat
def hintOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH : List Nat) (kid : List Nat) (k m h : Nat) : Bool :=
  bif Nat.blt h cuts.length then (match nth cuts h with | some c => cutState k kid c | none => false) else
  let h1 := h - cuts.length
  bif Nat.blt h1 D.length then (match nth D h1 with
    | some e => Nat.ble k e.2.1 && Nat.ble m e.2.2 && Nat.beq e.1.length kid.length && kid.all (fun x => mem1 x e.1)
    | none => false) else
  let h2 := h1 - D.length
  bif Nat.blt h2 4096 then pairK T m (h2 / 64) (h2 % 64) kid else
  match nth CH (h2 - 4096) with
  | some c => chainK T m c kid
  | none => false
def autoK (T : Nat) (CP : List Nat) (kid : List Nat) (m : Nat) : Bool :=
  CP.any (fun c => bif Nat.blt c 4096 then pairK T m (c / 64) (c % 64) kid else chainK T m (c - 4096) kid)
def checkKids (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List (List Nat × Nat × Nat) → List Nat → Option (List Nat)
  | [], hs => some hs
  | (kid, k, m) :: ks, hs =>
    bif Nat.blt (k + 1) kid.length || autoK T CP kid m then checkKids T cuts D CH CP ks hs else
    match hs with
    | [] => none
    | h :: hs' => bif hintOKM T cuts D CH kid k m h then checkKids T cuts D CH CP ks hs' else none
def stOKM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) (e : EntM) (hs : List Nat) : Option (List Nat) :=
  bif asc e.1 && !(mem1 T e.1) then checkKids T cuts D CH CP (kidsOf e.1 e.2.1 e.2.2) hs else none
def loopM (T : Nat) (cuts : List CutV) (D : List EntM) (CH CP : List Nat) : List EntM → List Nat → Bool
  | [], _ => true
  | e :: es, hs => match stOKM T cuts D CH CP e hs with
    | none => false
    | some hs' => loopM T cuts D CH CP es hs'

def decSt (WS : List (List Nat)) (B : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, c => bif Nat.beq c 0 then [] else get16D WS (c % B - 1) :: decSt WS B f (c / B)
def decD (WS : List (List Nat)) (B t : Nat) (cs : List Nat) : List EntM :=
  cs.map (fun c => (decSt WS B 16 (c / 4), t - c % 4, c % 4))
def DeadN (T : Nat) (e : EntM) : Prop := ∀ n, ¬LiveM (W T) n e.2.1 e.2.2 (e.1.map W).toFinset
def LevelM (T : Nat) (D : List EntM) : Prop := ∀ e ∈ D, DeadN T e
theorem LevelM_nil (T : Nat) : LevelM T [] := fun _ h => by cases h
theorem LevelM_append {T D1 D2} (h1 : LevelM T D1) (h2 : LevelM T D2) : LevelM T (D1 ++ D2) := by
  intro e he; rcases List.mem_append.mp he with h | h
  · exact h1 e h
  · exact h2 e h
theorem checkKids_ok {T cuts D CH CP} : ∀ (ks : List (List Nat × Nat × Nat)) (hs r : List Nat),
    checkKids T cuts D CH CP ks hs = some r → ∀ x ∈ ks, (Nat.blt (x.2.1 + 1) x.1.length || autoK T CP x.1 x.2.2) = true ∨
      ∃ h, hintOKM T cuts D CH x.1 x.2.1 x.2.2 h = true
  | [], _, _, _ => fun _ hx => by cases hx
  | (kid, k, m) :: ks, hs, r, hc => by
    intro x hx
    unfold checkKids at hc
    cases he : (Nat.blt (k + 1) kid.length || autoK T CP kid m)
    · rw [he] at hc; simp only [Bool.cond_false] at hc
      cases hs with
      | nil => cases hc
      | cons h hs' =>
        simp only at hc
        cases hh : hintOKM T cuts D CH kid k m h
        · rw [hh] at hc; cases hc
        · rw [hh] at hc; simp only [Bool.cond_true] at hc
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Or.inr ⟨h, hh⟩
          · exact checkKids_ok ks hs' r hc x hx
    · rw [he] at hc; simp only [Bool.cond_true] at hc
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inl he
      · exact checkKids_ok ks hs r hc x hx
theorem kid_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {kid : List Nat} {k m : Nat} (nd : (kid.map W).Nodup)
    (h : (Nat.blt (k + 1) kid.length || autoK T CP kid m) = true ∨ ∃ h, hintOKM T cuts D CH kid k m h = true) :
    ∀ n, ¬LiveM (W T) n k m (kid.map W).toFinset := by
  intro n run
  rcases h with h | ⟨hh, h⟩
  · rcases Bool.or_eq_true_iff.mp h with h | h
    · have := run.size
      rw [List.toFinset_card_of_nodup nd, List.length_map] at this
      simp only [Nat.blt_eq] at h; omega
    · obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
      cases hb : Nat.blt c 4096
      · rw [hb] at hc; exact chainK_ok hc n run
      · rw [hb] at hc; exact pairK_ok hc n run
  unfold hintOKM at h
  cases hb : Nat.blt hh cuts.length
  · rw [hb] at h; simp only [Bool.cond_false] at h
    cases hb1 : Nat.blt (hh - cuts.length) D.length
    · rw [hb1] at h; simp only [Bool.cond_false] at h
      cases hb2 : Nat.blt (hh - cuts.length - D.length) 4096
      · rw [hb2] at h; simp only [Bool.cond_false] at h
        cases hn : nth CH (hh - cuts.length - D.length - 4096) with
        | none => rw [hn] at h; exact Bool.noConfusion h
        | some c => rw [hn] at h; exact chainK_ok h n run
      · rw [hb2] at h; simp only [Bool.cond_true] at h
        exact pairK_ok h n run
    · rw [hb1] at h; simp only [Bool.cond_true] at h
      cases hn : nth D (hh - cuts.length) with
      | none => rw [hn] at h; exact Bool.noConfusion h
      | some e =>
        rw [hn] at h
        simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true] at h
        obtain ⟨⟨⟨hk, hm⟩, hl⟩, hsub⟩ := h
        have de := hD e (nth_mem hn)
        have sub : (kid.map W).toFinset ⊆ (e.1.map W).toFinset := by
          intro v hv
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
          have := hsub x hx
          simp only [mem1, List.any_eq_true] at this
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
      exact stateCut (hcuts c (nth_mem hn)) hraw nd h n m run

theorem delN_map {w : Nat} (hw : w < 2 ^ 64) : ∀ (l : List Nat), (∀ x ∈ l, x < 2 ^ 64) →
    (delN w l).map W = (l.map W).erase (W w)
  | [], _ => rfl
  | x :: xs, h => by
    have ih := delN_map hw xs (fun y hy => h y (List.mem_cons_of_mem _ hy))
    by_cases e : x = w
    · subst e; simp only [delN, Nat.beq_refl, Bool.cond_true, List.map_cons, List.erase_cons_head]
    · have ne : W x ≠ W w := fun h' => e (W_inj (h x (List.mem_cons_self ..)) hw h')
      simp only [delN, nbeq e, Bool.cond_false, List.map_cons]
      rw [List.erase_cons_tail (by simpa only [beq_iff_eq] using ne), ih]
theorem delN_sub (w : Nat) : ∀ (l : List Nat), ∀ x ∈ delN w l, x ∈ l
  | [], _, h => by cases h
  | y :: ys, x, h => by
    unfold delN at h
    cases hb : Nat.beq y w
    · rw [hb] at h; simp only [Bool.cond_false] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (delN_sub w ys x h)
    · rw [hb] at h; simp only [Bool.cond_true] at h
      exact List.mem_cons_of_mem _ h
theorem bin_comm2 {d : Nat} (hd : d < 2) (a b : Sig) : bin d a b = bin d b a := by
  have : d = 0 ∨ d = 1 := by omega
  rcases this with rfl | rfl
  · simp only [bin, ite_true, BitVec.and_comm]
  · simp only [bin, Nat.reduceEqDiff, ite_false, ite_true, BitVec.or_comm]
theorem mem1_of {z : Nat} {s : List Nat} (h : z ∈ s) : mem1 z s = true :=
  List.any_eq_true.mpr ⟨z, h, Nat.beq_refl z⟩
theorem kept_ins (X : Sig) (U : Finset Sig) :
    (if decide (X ∈ U) then insert X (U.erase X) else U.erase X) = U := by
  by_cases h : X ∈ U
  · simp only [decide_eq_true h, ite_true, Finset.insert_erase h]
  · simp only [decide_eq_false h, Bool.false_eq_true, ite_false, Finset.erase_eq_of_notMem h]
theorem not_mem1 {z : Nat} {s : List Nat} (h : W z ∉ (s.map W).toFinset) : mem1 z s = false := by
  cases hm1 : mem1 z s
  · rfl
  · obtain ⟨w, hw, ew⟩ := List.any_eq_true.mp hm1
    exact absurd (List.mem_toFinset.mpr (List.mem_map_of_mem hw)) (by rw [Nat.eq_of_beq_eq_true ew]; exact h)

theorem state_dead {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D)
    {e : EntM} {hs r : List Nat} (h : stOKM T cuts D CH CP e hs = some r) : DeadN T e := by
  classical
  obtain ⟨s, k, m⟩ := e
  unfold stOKM at h
  cases hst : (asc s && !(mem1 T s))
  · rw [hst] at h; cases h
  rw [hst] at h; simp only [Bool.cond_true] at h
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at hst
  obtain ⟨hasc, hTs⟩ := hst
  obtain ⟨snd, swnd⟩ := asc_nodup hasc
  have s64 := (asc_ok hasc).2
  have allk := checkKids_ok _ hs r h
  have memS : ∀ {A : Sig}, A ∈ (s.map W).toFinset → ∃ a ∈ s, W a = A := by
    intro A hA; exact List.mem_map.mp (List.mem_toFinset.mp hA)
  have kill : ∀ x ∈ kidsOf s k m, (x.1.map W).Nodup → ∀ n, ¬LiveM (W T) n x.2.1 x.2.2 (x.1.map W).toFinset :=
    fun x hx nd => kid_dead hraw hcuts hD nd (allk x hx)
  have s64' : ∀ x ∈ s, x < 2 ^ 64 := s64
  intro n run
  cases n with
  | zero =>
    obtain ⟨eq, _⟩ := run
    have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
  | succ n =>
  rcases run with ⟨eq, _⟩ | ⟨U, A, B, d, hd, hk, hS, hA, hB, hAB, hf, tail⟩ | ⟨U, A, hm, hS, hA, hf, tail⟩
  · have : W T ∈ (s.map W).toFinset := by rw [eq]; exact Finset.mem_singleton_self _
    obtain ⟨a, ha, ea⟩ := memS this
    rw [W_inj (s64 a ha) hT ea] at ha
    rw [mem1_of ha] at hTs; exact Bool.noConfusion hTs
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
        rw [W_nb]; rcases hcase with ⟨ex, ey⟩ | ⟨ex, ey⟩
        · rw [ex, ey]
        · rw [ex, ey, bin_comm2 hd]
      have hf' : W (nb d x y) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
      let rest := delN y (delN x s)
      let ka := decide (W x ∈ U)
      let kb := decide (W y ∈ U)
      let kid : List Nat × Nat × Nat := (nb d x y :: kept ka x (kept kb y rest), k - 1, m)
      have rest_map : rest.map W = ((s.map W).erase (W x)).erase (W y) := by
        have h1 := delN_map (s64 x hx) s s64'
        have h2 := delN_map (s64 y hy) (delN x s) (fun t ht => s64 t (delN_sub _ _ t ht))
        rw [h1] at h2; exact h2
      have kmem : kid ∈ kidsOf s k m := by
        unfold kidsOf
        apply List.mem_append_left
        rw [Nat.blt_eq.mpr hk]; simp only [Bool.cond_true]
        refine List.mem_flatMap.mpr ⟨x, hx, List.mem_flatMap.mpr ⟨y, hy, ?_⟩⟩
        rw [Nat.blt_eq.mpr hxy]; simp only [Bool.cond_true]
        unfold twoKids
        refine List.mem_flatMap.mpr ⟨d, by have : d = 0 ∨ d = 1 := by omega
                                           rcases this with rfl | rfl <;> simp, ?_⟩
        have c1 : (Nat.beq (nb d x y) 0 || Nat.beq (nb d x y) full || mem1 (nb d x y) s) = false := by
          simp only [Bool.or_eq_false_iff]
          exact ⟨⟨nbeq fun e => zp.1 (by rw [Zeq, e]; rfl), nbeq fun e => zp.2 (by rw [Zeq, e, W_full])⟩, not_mem1 hf'⟩
        dsimp only; rw [c1]; simp only [Bool.cond_false]
        exact List.mem_flatMap.mpr ⟨ka, by cases ka <;> simp, List.mem_map.mpr ⟨kb, by cases kb <;> simp, rfl⟩⟩
      have kmap : kid.1.map W = W (nb d x y) :: kept ka (W x) (kept kb (W y) (((s.map W).erase (W x)).erase (W y))) := by
        simp only [kid, List.map_cons, map_kept, ← rest_map]
      have restS : (((s.map W).erase (W x)).erase (W y)).toFinset = (U.erase (W x)).erase (W y) := by
        rw [erase_fin (swnd.erase _), erase_fin swnd, Seq]
        ext j; simp only [Finset.mem_erase, Finset.mem_insert]
        exact ⟨fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, hj.elim (fun h => absurd h haj) (fun h => h.elim (fun h => absurd h hbj) id)⟩,
               fun ⟨hbj, haj, hj⟩ => ⟨hbj, haj, Or.inr (Or.inr hj)⟩⟩
      have hxy' : W x ≠ W y := fun e => (Nat.ne_of_lt hxy) (W_inj (s64 x hx) (s64 y hy) e)
      have kfin : (kid.1.map W).toFinset = insert (bin d (W a) (W b)) U := by
        rw [kmap, List.toFinset_cons, kept_fin, kept_fin, restS, Zeq]
        congr 1
        exact kept_insert_erase (W x) (W y) U
      have rnd : (((s.map W).erase (W x)).erase (W y)).Nodup := (swnd.erase _).erase _
      have xr : W x ∉ ((s.map W).erase (W x)).erase (W y) := fun h => swnd.not_mem_erase (List.mem_of_mem_erase h)
      have yr : W y ∉ ((s.map W).erase (W x)).erase (W y) := (swnd.erase _).not_mem_erase
      have nd : (kid.1.map W).Nodup := by
        rw [kmap]
        refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (kept_nd kb _ _ rnd yr) ?_⟩
        · intro hz
          apply hf'
          apply List.mem_toFinset.mpr
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hx
          rcases mem_kept hz with e | hz
          · rw [e]; exact List.mem_map_of_mem hy
          · exact List.mem_of_mem_erase (List.mem_of_mem_erase hz)
        · intro hz; rcases mem_kept hz with e | hz
          · exact hxy' e
          · exact xr hz
      exact kill kid kmem nd n (kfin ▸ tail)
    rcases Nat.lt_or_gt_of_ne hab with hlt | hlt
    · exact key a b ha hb hlt (Or.inl ⟨rfl, rfl⟩)
    · exact key b a hb ha hlt (Or.inr ⟨rfl, rfl⟩)
  · obtain ⟨a, ha, rfl⟩ := memS (hS ▸ Finset.mem_insert_self _ _)
    have Zeq : neg (W a) = W (Nat.xor a full) := W_xor_full.symm
    have hf' : W (Nat.xor a full) ∉ (s.map W).toFinset := by rw [← Zeq, hS]; exact hf
    let rest := delN a s
    let ka := decide (W a ∈ U)
    let kid : List Nat × Nat × Nat := (Nat.xor a full :: kept ka a rest, k, m - 1)
    have rest_map : rest.map W = (s.map W).erase (W a) := delN_map (s64 a ha) s s64'
    have kmem : kid ∈ kidsOf s k m := by
      unfold kidsOf
      apply List.mem_append_right
      rw [Nat.blt_eq.mpr hm]; simp only [Bool.cond_true]
      refine List.mem_flatMap.mpr ⟨a, ha, ?_⟩
      unfold notKids
      dsimp only; rw [not_mem1 hf']; simp only [Bool.cond_false]
      exact List.mem_map.mpr ⟨ka, by cases ka <;> simp, rfl⟩
    have kmap : kid.1.map W = W (Nat.xor a full) :: kept ka (W a) ((s.map W).erase (W a)) := by
      simp only [kid, List.map_cons, map_kept, ← rest_map]
    have kfin : (kid.1.map W).toFinset = insert (neg (W a)) U := by
      rw [kmap, List.toFinset_cons, kept_fin, erase_fin swnd, hS, Zeq]
      congr 1
      rw [Finset.erase_insert_eq_erase]
      exact kept_ins (W a) U
    have nd : (kid.1.map W).Nodup := by
      rw [kmap]
      refine List.nodup_cons.mpr ⟨?_, kept_nd ka _ _ (swnd.erase _) swnd.not_mem_erase⟩
      intro hz
      apply hf'
      apply List.mem_toFinset.mpr
      rcases mem_kept hz with e | hz
      · rw [e]; exact List.mem_map_of_mem ha
      · exact List.mem_of_mem_erase hz
    exact kill kid kmem nd n (kfin ▸ tail)
theorem loopM_ok {R : List Nat} {Tp T : Nat} {cuts : List CutV} {D : List EntM} {CH CP : List Nat}
    (hT : T < 2 ^ 64) (hraw : rawOK T Tp = true) (hcuts : ∀ x ∈ cuts, CutP true R Tp x) (hD : LevelM T D) :
    ∀ (D' : List EntM) (hs : List Nat), loopM T cuts D CH CP D' hs = true → LevelM T D'
  | [], _, _ => LevelM_nil T
  | e :: es, hs, h => by
    unfold loopM at h
    cases hst : stOKM T cuts D CH CP e hs with
    | none => rw [hst] at h; exact Bool.noConfusion h
    | some hs' =>
      rw [hst] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact state_dead hT hraw hcuts hD hst
      · exact loopM_ok hT hraw hcuts hD es hs' h x hx

theorem getD_mem_of {l : List Sig} {i : Nat} {x : Sig} (h : l.getD i zero = x) (hx : x ≠ zero) : x ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases e : l[i]? with
  | none => rw [e] at h; exact absurd h.symm hx
  | some y => rw [e] at h; simp only [Option.getD_some] at h; rw [← h]; exact List.mem_of_getElem? e
theorem gate_split (w : List Sig) (g : Gate)
    (h : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper (gv w g)) (hn : gv w g ∉ w) :
    (isNot g = false ∧ ∃ d a b, d < 2 ∧ a ∈ w ∧ b ∈ w ∧ proper a ∧ proper b ∧ a ≠ b ∧ gv w g = bin d a b) ∨
    (isNot g = true ∧ ∃ a ∈ w, proper a ∧ gv w g = neg a) := by
  cases hg : isNot g
  · left
    refine ⟨rfl, ?_⟩
    have e : w.map (nrm false) = w := by
      conv_rhs => rw [← List.map_id w]
      exact List.map_congr_left (fun a _ => nrm_false a)
    have r := gate_rep false w g h (fun _ => hg)
    rw [e] at r
    rcases r with r | ⟨_, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩
    · unfold Repr represented at r; rw [nrm_false] at r
      exact absurd hp (r.resolve_left hn)
    · rw [nrm_false] at eq
      exact ⟨d, a, b, by rcases hd with hd | ⟨hd, _⟩; exact hd; exact Bool.noConfusion hd, ha, hb, pa, pb, hab, eq⟩
  · right
    refine ⟨rfl, ?_⟩
    obtain ⟨o, l⟩ := g
    have ho : o = GateOp.not := by cases o <;> simp only [isNot] at hg <;> first | rfl | exact Bool.noConfusion hg
    subst ho
    cases l with
    | nil => exact absurd hp (by simp only [gv, List.map_nil, List.headD_nil]; exact fun h => h.2 (by decide))
    | cons i l =>
      have hv : gv w ⟨GateOp.not, i :: l⟩ = neg (w.getD i zero) := rfl
      rw [hv] at hp ⊢
      have pa := proper_neg hp
      exact ⟨w.getD i zero, getD_mem_of rfl pa.1, pa, rfl⟩
theorem extractM {T : Sig} (gs : List Gate) (w : List Sig)
    (legal : ∀ g ∈ gs, g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (hp : proper T) (hout : T ∈ execute gs w) :
    ∃ n S, LiveM T n (gs.countP (fun g => !isNot g)) (gs.countP isNot) S ∧ ∀ a ∈ S, a ∈ w := by
  classical
  induction gs generalizing w with
  | nil => exact ⟨0, {T}, LiveM.stop' 0 _ _ hp, fun a ha => by rw [Finset.mem_singleton.mp ha]; exact hout⟩
  | cons g gs ih =>
    obtain ⟨n, S, run, sub⟩ := ih (w ++ [gv w g]) (fun a ha => legal a (List.mem_cons_of_mem _ ha)) hout
    have c1 : (g :: gs).countP (fun g => !isNot g) = gs.countP (fun g => !isNot g) + (if isNot g then 0 else 1) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
    have c2 : (g :: gs).countP isNot = gs.countP isNot + (if isNot g then 1 else 0) := by
      rw [List.countP_cons]; try (cases isNot g <;> simp)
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
      rcases gate_split w g (legal g (List.mem_cons_self ..)) zp hzw with ⟨hg, d, a, b, hd, ha, hb, pa, pb, hab, eq⟩ | ⟨hg, a, ha, pa, eq⟩
      · rw [hg]; simp only [Bool.false_eq_true, ite_false, Nat.add_zero]
        refine ⟨n + 1, insert a (insert b (S.erase z)), ?_, ?_⟩
        · apply LiveM.two' hd pa pb hab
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
        · apply LiveM.one' pa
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
theorem two_nots_of {T p0 p1 p2 p3 : Nat} (hnm : nm2OK T p0 p1 p2 p3 = true) (C : Circuit)
    (legal : PEqualNP.MetaComplexity.FanInTwo C)
    (correct : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = fOf T x) : 2 ≤ C.gates.countP isNot := by
  classical
  simp only [nm2OK, Bool.and_eq_true, Nat.blt_eq, Bool.not_eq_true'] at hnm
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩, h01'⟩, h12'⟩, h23'⟩, ht0⟩, ht1⟩, ht2⟩, ht3⟩ := hnm
  have h01 : p0 &&& p1 = p0 := Nat.eq_of_beq_eq_true h01'
  have h12 : p1 &&& p2 = p1 := Nat.eq_of_beq_eq_true h12'
  have h23 : p2 &&& p3 = p2 := Nat.eq_of_beq_eq_true h23'
  have twoNots : 2 ≤ C.gates.countP isNot := by
    by_contra hlt2
    have hle1 : C.gates.countP isNot ≤ 1 := by omega
    let x := fun p : Nat => List.ofFn fun i : Fin 6 => p.testBit i
    have eval_bit : ∀ (p : Nat) (hp : p < 64), C.eval (x p) = T.testBit p := by
      intro p hp
      rw [correct]; unfold fOf; have := ti_row ⟨p, hp⟩; simp only at this; rw [this]
    rcases Nat.eq_zero_or_pos (C.gates.countP isNot) with h0 | hpos
    · have hno : ∀ g ∈ C.gates, isNot g = false := fun g hg => Bool.eq_false_iff.mpr (List.countP_eq_zero.mp h0 g hg)
      have hw : (C.wires (x p1)).getD C.output false = true :=
        wires_mono C.gates (mono_ops C.gates legal hno) _ _ (by simp only [List.length_ofFn]) (le_inputs p0 p1 h01) C.output
          ((eval_bit p0 hp0).trans ht0 ▸ rfl)
      have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
      simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
    · have h1 : C.gates.countP isNot = 1 := by omega
      obtain ⟨pre, g, post, eqg, hgnot, hpre, hpost⟩ := foldl_split_not C.gates h1
      have lgpre : ∀ q ∈ pre, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_left _ hq)
      have lgpost : ∀ q ∈ post, q.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ q.inputs.length ≤ 2 :=
        fun q hq => legal q (eqg ▸ List.mem_append_right _ (List.mem_cons_of_mem _ hq))
      have hgop : g.op = GateOp.not := by cases hgo : g.op <;> simp only [isNot, hgo] at hgnot <;> first | exact False.elim (Bool.false_ne_true hgnot) | rfl
      let stepW := fun (w : List Bool) (q : Gate) => w ++ [q.op.eval (q.inputs.map fun j => w.getD j false)]
      let preW := fun p : Nat => pre.foldl stepW (x p)
      let gval := fun p : Nat => g.op.eval (g.inputs.map fun j => (preW p).getD j false)
      have wsplit : ∀ p : Nat, C.wires (x p) = post.foldl stepW (preW p ++ [gval p]) := by
        intro p; unfold Circuit.wires; rw [eqg, List.foldl_append, List.foldl_cons]
      have hpre01 : ∀ i, (preW p0).getD i false = true → (preW p1).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p0) (x p1) rfl (le_inputs p0 p1 h01)
      have hpre12 : ∀ i, (preW p1).getD i false = true → (preW p2).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p1) (x p2) rfl (le_inputs p1 p2 h12)
      have hpre23 : ∀ i, (preW p2).getD i false = true → (preW p3).getD i false = true :=
        wires_mono pre (mono_ops pre lgpre hpre) (x p2) (x p3) rfl (le_inputs p2 p3 h23)
      have l01 : (preW p0).length = (preW p1).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      have l23 : (preW p2).length = (preW p3).length := by
        dsimp only [preW, stepW]; rw [wires_len, wires_len]; simp only [x, List.length_ofFn]
      cases hv1 : gval p1
      · have hv2 : gval p2 = false := by
          by_contra hv2t
          have h2t : gval p2 = true := by cases hq : gval p2; exact absurd (by simp only [hq]) hv2t; rfl
          have := not_eval_anti g hgop hpre12 h2t
          change gval p1 = true at this
          rw [hv1] at this; exact Bool.noConfusion this
        have hv3 : gval p3 = false := by
          by_contra hv3t
          have h3t : gval p3 = true := by cases hq : gval p3; exact absurd (by simp only [hq]) hv3t; rfl
          have := not_eval_anti g hgop hpre23 h3t
          change gval p2 = true at this
          rw [hv2] at this; exact Bool.noConfusion this
        have hstep23 := le_step_eq l23 hpre23 (hv2.trans hv3.symm)
        have hw : (C.wires (x p3)).getD C.output false = true := by
          rw [wsplit p3]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p2 ++ [gval p2]) (preW p3 ++ [gval p3]) (by simp only [List.length_append, List.length_cons, List.length_nil, l23]) hstep23 C.output
          rw [← wsplit p2]; exact (eval_bit p2 hp2).trans ht2
        have hq0 : C.eval (x p3) = false := (eval_bit p3 hp3).trans ht3
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
      · have hv0 : gval p0 = true := not_eval_anti g hgop hpre01 hv1
        have hstep01 := le_step_eq l01 hpre01 (hv0.trans hv1.symm)
        have hw : (C.wires (x p1)).getD C.output false = true := by
          rw [wsplit p1]
          apply wires_mono post (mono_ops post lgpost hpost) (preW p0 ++ [gval p0]) (preW p1 ++ [gval p1]) (by simp only [List.length_append, List.length_cons, List.length_nil, l01]) hstep01 C.output
          rw [← wsplit p0]; exact (eval_bit p0 hp0).trans ht0
        have hq0 : C.eval (x p1) = false := (eval_bit p1 hp1).trans ht1
        simp only [Circuit.eval] at hq0; rw [hw] at hq0; exact Bool.noConfusion hq0
  exact twoNots
theorem lowerSplit {T Tp V Lf p0 p1 p2 p3 : Nat} {E}
    (hraw : rawOK T Tp = true) (hnm : nm2OK T p0 p1 p2 p3 = true)
    (hB : baseOK Tp [0, 1, 2, 3, 4, 5] E = true) (hf : LowN true [0, 1, 2, 3, 4, 5] Tp Lf) (hV : V ≤ Lf + 3)
    (hroot : LevelM T [([0, 1, 2, 3, 4, 5].map xN, V - 3, 2)])
    {t : Nat} (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T) t) (hlt : t < V) : False := by
  classical
  obtain ⟨C, legal, hs, correct⟩ := h
  change C.gates.length ≤ t at hs
  have two := two_nots_of hnm C legal correct
  have hsum := countP_split C.gates
  have b := baseOK_ok hB
  have hT64 : T < 2 ^ 64 := by simp only [rawOK, Bool.and_eq_true, Nat.blt_eq] at hraw; exact hraw.1
  have pT : proper (W T) := by
    rcases rawOK_W hraw with e | e
    · rw [e]; exact b.2.2.2.2.2
    · rw [e]; apply proper_neg; rw [neg_neg']; exact b.2.2.2.2.2
  have goalEq : (execute C.gates theInputs).getD C.output zero = W T := by
    apply BitVec.eq_of_getLsbD_eq; intro j hj; let r : Row := ⟨j, hj⟩
    exact (theEval C legal C.output r).trans ((correct (sample r)).trans (theTable T r).symm)
  obtain ⟨n, S, run, sub⟩ := extractM C.gates theInputs legal pT (getD_mem_of goalEq pT.1)
  have eqS : S = theInputs.toFinset := by
    ext a; constructor
    · exact fun h => List.mem_toFinset.mpr (sub a h)
    · intro ha
      obtain ⟨r, s, hd, iso⟩ := b.2.2.2.2.1 a (List.mem_toFinset.mp ha)
      have hd' : bit r (W T) ≠ bit s (W T) := by
        rcases rawOK_W hraw with e | e
        · rwa [e]
        · rw [e, bit_neg, bit_neg]; intro h'; exact hd (by simpa only [Bool.not_inj_iff] using h')
      obtain ⟨v, hv, hne⟩ := run.diff r s hd'
      by_cases veq : v = a
      · exact veq ▸ hv
      · exact absurd (iso v (sub v hv) veq) hne
  rw [eqS] at run
  by_cases m3 : 3 ≤ C.gates.countP isNot
  · have nc : ¬Constant (restrictRows id (observe (W T))) := observe_proper pT
    obtain ⟨q, nx, r2, hT, le2⟩ := run.contract id nc (Reach.start (u := true) (roots := theInputs.map observe))
      (fun s hs => Or.inl (List.mem_map_of_mem (List.mem_toFinset.mp hs)))
    have := hf q nx r2 (avail_raw hraw id hT)
    omega
  · have m2 : C.gates.countP isNot = 2 := by omega
    rw [m2] at run
    have run' := run.mono (k' := V - 3) (m' := 2) (by omega) (Nat.le_refl _)
    have e : (([0, 1, 2, 3, 4, 5].map xN).map W).toFinset = theInputs.toFinset := by
      simp only [theInputs, rootsW, List.map_map]; rfl
    exact hroot _ (List.mem_singleton_self _) n (by rw [e]; exact run')
def w0 : Nat := 0xffff0000ffff0000
def w1 : Nat := 0xff00ff00ff00ff00
def w2 : Nat := 0xffffffff00000000
def w3 : Nat := 0xf0f0f0f0f0f0f0f0
def w4 : Nat := 0xcccccccccccccccc
def w5 : Nat := 0xaaaaaaaaaaaaaaaa
def w6 : Nat := 0xfcfcfcfcfcfcfcfc
def w7 : Nat := 0xffffffffcccccccc
def w8 : Nat := 0xaaaa0000aaaa0000
def w9 : Nat := 0x5555ffff5555ffff
def w10 : Nat := 0xff00ff33ff33ff
def w11 : Nat := 0xffccffcccccccccc
def w12 : Nat := 0xffffffffff00ff00
def w13 : Nat := 0xff00ff00cc00cc00
def w14 : Nat := 0xffffff00ffffff00
def w15 : Nat := 0xff00ff0000000000
def w16 : Nat := 0xffffffffffff0000
def w17 : Nat := 0xf000f000f000f000
def w18 : Nat := 0xfffcfffcfcfcfcfc
def w19 : Nat := 0xf0f0f000f0f0f000
def w20 : Nat := 0xffccffccffccffcc
def w21 : Nat := 0xaaaaaaaa88888888
def w22 : Nat := 0xfcfcfcfccccccccc
def w23 : Nat := 0xfffffffff000f000
def w24 : Nat := 0xaaaaaa00aaaaaa00
def w25 : Nat := 0x555555ff555555ff
def w26 : Nat := 0xf0f0f0f000000000
def w27 : Nat := 0xfc00fc00fc00fc00
def w28 : Nat := 0xff000000ff000000
def w29 : Nat := 0xfcfcfc00fcfcfc00
def w30 : Nat := 0xfffffffff0f0f0f0
def w31 : Nat := 0xffff0000cccc0000
def w32 : Nat := 0xf0f00000f0f00000
def w33 : Nat := 0x5555ffff4444cccc
def w34 : Nat := 0xffff000000000000
def w35 : Nat := 0x5555ffff5500ff00
def w36 : Nat := 0xaaaaaaaaaa00aa00
def w37 : Nat := 0xffffffffffccffcc
def w38 : Nat := 0xfcfcfcfc00000000
def w39 : Nat := 0xfff0fff0f0f0f0f0
def w40 : Nat := 0xffffff00cccccc00
def w41 : Nat := 0xffffff00ffffff
def w42 : Nat := 0xffffff00ffff0000
def w43 : Nat := 0xffffff0000000000
def w44 : Nat := 0xfcfcfcccfcfcfccc
def w45 : Nat := 0xff00ff00ff000000
def w46 : Nat := 0xfffffffff0f00000
def w47 : Nat := 0xffffccccffffcccc
def w48 : Nat := 0xffffffffaaaa0000
def w49 : Nat := 0xfff0fff0fcf0fcf0
def w50 : Nat := 0xaaaaaaaaaaaa0000
def w51 : Nat := 0x55ff000055ff0000
def w52 : Nat := 0xffffff00ff00ff00
def w53 : Nat := 0xff00ff00ffffff
def w54 : Nat := 0xfff0fff0fff0fff0
def w55 : Nat := 0xaa00aa00aa00aa00
def w56 : Nat := 0xfffffffffc00fc00
def w57 : Nat := 0xfcfc0000fcfc0000
def w58 : Nat := 0xffffffffffffcccc
def w59 : Nat := 0xff00ff33003300
def w60 : Nat := 0xffffffffff000000
def w61 : Nat := 0xffffffcccccccccc
def w62 : Nat := 0xddddffffcccccccc
def w63 : Nat := 0xff00ff00000000
def w64 : Nat := 0x55ff55ff55ff55ff
def w65 : Nat := 0xfc00fc00cc00cc00
def w66 : Nat := 0xffff0000ffff3300
def w67 : Nat := 0xaaaa8888aaaa8888
def w68 : Nat := 0xff00ff00f000f000
def w69 : Nat := 0x5555ffff00000000
def w70 : Nat := 0xfffcfffcff00ff00
def w71 : Nat := 0xffaaff00ffaaff00
def w72 : Nat := 0xffffff00ffffcc00
def w73 : Nat := 0xfffffffffcfc0000
def w74 : Nat := 0xffccffcc00000000
def w75 : Nat := 0xffffaa00ffffaa00
def w76 : Nat := 0xfffff000fffff000
def w77 : Nat := 0x5555777755557777
def w78 : Nat := 0xff00ff00fc00fc00
def w79 : Nat := 0xfffc0000fcfc0000
def w80 : Nat := 0xa0a0a0a0a0a0a0a0
def w81 : Nat := 0xf0f0f0f0c0c0c0c0
def w82 : Nat := 0xfffffffff0f0f000
def w83 : Nat := 0xfcfcfcfcfc00fc00
def w84 : Nat := 0xf000f030f030f0
def w85 : Nat := 0xff000000ff0000
def w86 : Nat := 0xaaaaaaaa00000000
def w87 : Nat := 0xfffff0f0fffff0f0
def w88 : Nat := 0xf0f0f0f0f000f000
def w89 : Nat := 0xfcccfcccfcccfccc
def w90 : Nat := 0xfff0ff00fff0ff00
def w91 : Nat := 0xfff0fff0ff00ff00
def w92 : Nat := 0xffffffffffffff00
def w93 : Nat := 0xffffff00ffccff00
def w94 : Nat := 0xffff0000f0f00000
def w95 : Nat := 0xffff0000ff000000
def w96 : Nat := 0x5500ff005500ff00
def w97 : Nat := 0xfffffc00fffffc00
def w98 : Nat := 0xfffffcfcffff0000
def w99 : Nat := 0x33003300
def w100 : Nat := 0x5555ffff55550000
def w101 : Nat := 0xfc00fc30fc30fc
def w102 : Nat := 0xff00ff33cc33cc
def w103 : Nat := 0xccfcccfcfcfcfcfc
def w104 : Nat := 0xfdfdfffffcfcfcfc
def w105 : Nat := 0xf0f0c0c0f0f0c0c
def w106 : Nat := 0xff000000ff00
def w107 : Nat := 0xcccccc00cccccc00
def w108 : Nat := 0xff00f000ff00f000
def w109 : Nat := 0xffcc0000ffcc0000
def w110 : Nat := 0xffffcccccccccccc
def w111 : Nat := 0xfffff0f0ffff0000
def w112 : Nat := 0xffffffffaa00aa00
def w113 : Nat := 0xff00ff00aa000000
def w114 : Nat := 0xff00ff00ff00cc00
def w115 : Nat := 0xfff0ff00f0f00000
def w116 : Nat := 0xfffcff00fffcff00
def w117 : Nat := 0xff00ff00ff33ff
def w118 : Nat := 0xf000f000f000f0
def w119 : Nat := 0xf0c0f0c0f0c0f0c0
def w120 : Nat := 0xff00ff00
def w121 : Nat := 0xfafaf0f0fafaf0f0
def w122 : Nat := 0xaaaaa0a0aaaaa0a0
def w123 : Nat := 0xfff0fff000000000
def w124 : Nat := 0xfffff0f000000000
def w125 : Nat := 0x55555f5f55555f5f
def w126 : Nat := 0xff00ff00f0000000
def w127 : Nat := 0xfffcfffccccccccc
def w128 : Nat := 0xf5f5fffff0f0f0f0
def w129 : Nat := 0x5555ffff5400fc00
def w130 : Nat := 0xf000f000f000f00
def w131 : Nat := 0xffff0000ffff00
def w132 : Nat := 0x3333330033333300
def w133 : Nat := 0xccccffffcccccccc
def w134 : Nat := 0xfcfcccccfcfccccc
def w135 : Nat := 0xffaaffaaff00ff00
def w136 : Nat := 0xffffffccffffffcc
def w137 : Nat := 0xfff00000fff00000
def w138 : Nat := 0x33ffff0033ffff
def w139 : Nat := 0xf0a0f000f0a0f000
def w140 : Nat := 0xfaaaf000faaaf000
def w141 : Nat := 0xfafaf0f0aaaa0000
def w142 : Nat := 0xffaaff00aaaa0000
def w143 : Nat := 0xffffffffffaaff00
def w144 : Nat := 0xaaaaaa00aaaa0000
def w145 : Nat := 0xfcfcfcfcfcfc0000
def w146 : Nat := 0xffffff00f0f0f000
def w147 : Nat := 0xfffffffffcccfccc
def w148 : Nat := 0xfc00fc0000000000
def w149 : Nat := 0xf0c0f0c0c0c0c0c0
def w150 : Nat := 0xffcc0000cccc0000
def w151 : Nat := 0xf00ff0f0fffff
def w152 : Nat := 0xff00ff00cc00cc
def w153 : Nat := 0xff00ff0fffffff
def w154 : Nat := 0xff00ff55ffffff
def w155 : Nat := 0xffffff00cccccc
def w156 : Nat := 0x555555ff5555ffff
def w157 : Nat := 0xfffcf0f0fcfcf0f0
def w158 : Nat := 0x5555ffff5544ffcc
def w159 : Nat := 0xfffcff00fcfcfc00
def w160 : Nat := 0xafaaafaaafaaafaa
def w161 : Nat := 0xaa88aa88aa88aa88
def w162 : Nat := 0xaaaa0000aaaa
def w163 : Nat := 0xaa00aa00aa00aa
def w164 : Nat := 0xffcc0000ffcc
def w165 : Nat := 0xa0a08080a0a0808
def w166 : Nat := 0xcccc0000cccc
def w167 : Nat := 0xaaa0aaa0aaa0aaa
def w168 : Nat := 0x30003030303030
def w169 : Nat := 0xf0f0f0f0f0f00000
def w170 : Nat := 0xffccccccffcccccc
def w171 : Nat := 0xfffffffffff0fff0
def w172 : Nat := 0x5050f0f05050f0f0
def w173 : Nat := 0xfa00f000fa00f000
def w174 : Nat := 0xfafaf0f000000000
def w175 : Nat := 0xffaaff0000000000
def w176 : Nat := 0xaaaaaaaaaa88aa88
def w177 : Nat := 0xf0f0f0f0f0f0f000
def w178 : Nat := 0xfffcfffcffccffcc
def w179 : Nat := 0x33ffff3333ffff
def w180 : Nat := 0x5500ff5555ffff
def w181 : Nat := 0xff000033ff0000
def w182 : Nat := 0x55ff55ff55ff0000
def w183 : Nat := 0xfffffffffa00f000
def w184 : Nat := 0xaaaaaa0088888800
def w185 : Nat := 0xfffcff00fcfc0000
def w186 : Nat := 0x300ff0303ffff
def w187 : Nat := 0x3ffff0303ffff
def w188 : Nat := 0xff000033ff3300
def w189 : Nat := 0x555555ff777777ff
def w190 : Nat := 0xf5f5fffff4f4fcfc
def w191 : Nat := 0x5555ffff5555cccc
def w192 : Nat := 0xdd00ff00cc00cc00
def w193 : Nat := 0xddccffcccccccccc
def w194 : Nat := 0xaaaa0000aaaa2200
def w195 : Nat := 0xaaaa0000bbaa3300
def w196 : Nat := 0x5555ffff5555ddff

def s0_T : Nat := 7378697629483820646
def s0_R : List Nat := [0,1]
def s0_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2)]
set_option maxHeartbeats 0 in
theorem s0_B : baseOK s0_T s0_R s0_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s0_Z : List SliceD := []
theorem s0_Z_ok : ∀ p ∈ s0_Z, SliceProp true s0_R s0_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s0_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s0_t : Tabs := (s0_C.map (mkCut true s0_Z),[],[[]],[1,2],[0,3])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_tp : TabsP true s0_R s0_T s0_t := mkTabsP (cutsGood s0_Z_ok (by decide +kernel)) (by decide +kernel)
def s0_PM : List Nat := [2,4]
def s0_QM : List Nat := [1,8]
def s0_C16 := toC16 s0_t.cuts
def s0_K16 := toC16 (s0_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_cfg : DagCfg true s0_R s0_T s0_E s0_t 0 0 3 2 2 4 5 15 s0_PM s0_QM s0_C16 s0_K16 := mkDagCfg s0_B s0_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s0_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s0_d_2 : List (List Nat) := [[w5,w4]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_l_2 : LevelN true s0_T 2 s0_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s0_P 0 []) s0_cfg (LevelN_nil true s0_T 1) rfl rfl (by decide +kernel)
def s0_x_2 := toC16 s0_d_2
set_option maxRecDepth 16384 in
theorem s0_n_2 : 1 = s0_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s0_L : LowN true s0_R s0_T 3 := lowSearch s0_B s0_l_2 (by decide +kernel)

def s1_T : Nat := 13744632839234567870
def s1_R : List Nat := [0,1,2]
def s1_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s1_B : baseOK s1_T s1_R s1_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s1_s_0 : SliceProp true s1_R s1_T (85,3,[1,2],false) := mkSlice (w := 0) s1_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s1_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_Z_ok : ∀ p ∈ s1_Z, SliceProp true s1_R s1_T p := by
  intro p hp
  simp only [s1_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s1_s_0
set_option maxRecDepth 16384 in
def s1_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s1_t : Tabs := (s1_C.map (mkCut true s1_Z),[],[[]],[1,2,3,4,5,7],[0,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_tp : TabsP true s1_R s1_T s1_t := mkTabsP (cutsGood s1_Z_ok (by decide +kernel)) (by decide +kernel)
def s1_PM : List Nat := [2,4,8,16,32,128]
def s1_QM : List Nat := [1,64]
def s1_C16 := toC16 s1_t.cuts
def s1_K16 := toC16 (s1_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_cfg : DagCfg true s1_R s1_T s1_E s1_t 1 1 3 6 2 4 1365 4095 s1_PM s1_QM s1_C16 s1_K16 := mkDagCfg s1_B s1_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s1_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s1_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_l_3 : LevelN true s1_T 3 s1_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s1_P 2 [480]) s1_cfg (LevelN_nil true s1_T 2) rfl rfl (by decide +kernel)
def s1_x_3 := toC16 s1_d_3
set_option maxRecDepth 16384 in
theorem s1_n_3 : 1 = s1_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s1_L : LowN true s1_R s1_T 4 := lowSearch s1_B s1_l_3 (by decide +kernel)

def s2_T : Nat := 3182967604875373612
def s2_R : List Nat := [0,1,2]
def s2_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s2_B : baseOK s2_T s2_R s2_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s2_s_0 : SliceProp true s2_R s2_T (170,3,[1,2],false) := mkSlice (w := 1) s2_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s2_Z : List SliceD := [(170,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_Z_ok : ∀ p ∈ s2_Z, SliceProp true s2_R s2_T p := by
  intro p hp
  simp only [s2_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s2_s_0
set_option maxRecDepth 16384 in
def s2_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s2_t : Tabs := (s2_C.map (mkCut true s2_Z),[],[[]],[2,3,5],[0,1,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_tp : TabsP true s2_R s2_T s2_t := mkTabsP (cutsGood s2_Z_ok (by decide +kernel)) (by decide +kernel)
def s2_PM : List Nat := [4,8,32]
def s2_QM : List Nat := [1,2,16,64,128]
def s2_C16 := toC16 s2_t.cuts
def s2_K16 := toC16 (s2_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_cfg : DagCfg true s2_R s2_T s2_E s2_t 1 1 31 3 5 32 1057 32767 s2_PM s2_QM s2_C16 s2_K16 := mkDagCfg s2_B s2_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s2_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s2_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_l_3 : LevelN true s2_T 3 s2_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s2_P 2 [480]) s2_cfg (LevelN_nil true s2_T 2) rfl rfl (by decide +kernel)
def s2_x_3 := toC16 s2_d_3
set_option maxRecDepth 16384 in
theorem s2_n_3 : 1 = s2_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s2_L : LowN true s2_R s2_T 4 := lowSearch s2_B s2_l_3 (by decide +kernel)

def s3_T : Nat := 12442509728149187756
def s3_R : List Nat := [0,1,2]
def s3_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5)]
set_option maxHeartbeats 0 in
theorem s3_B : baseOK s3_T s3_R s3_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s3_Z : List SliceD := []
theorem s3_Z_ok : ∀ p ∈ s3_Z, SliceProp true s3_R s3_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s3_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s3_t : Tabs := (s3_C.map (mkCut true s3_Z),[],[[]],[2,3,5,7],[0,1,4,6])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_tp : TabsP true s3_R s3_T s3_t := mkTabsP (cutsGood s3_Z_ok (by decide +kernel)) (by decide +kernel)
def s3_PM : List Nat := [4,8,32,128]
def s3_QM : List Nat := [1,2,16,64]
def s3_C16 := toC16 s3_t.cuts
def s3_K16 := toC16 (s3_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_cfg : DagCfg true s3_R s3_T s3_E s3_t 0 0 15 4 4 16 4369 65535 s3_PM s3_QM s3_C16 s3_K16 := mkDagCfg s3_B s3_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s3_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s3_d_2 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_l_2 : LevelN true s3_T 2 s3_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s3_P 0 []) s3_cfg (LevelN_nil true s3_T 1) rfl rfl (by decide +kernel)
def s3_x_2 := toC16 s3_d_2
set_option maxRecDepth 16384 in
theorem s3_n_2 : 1 = s3_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s3_L : LowN true s3_R s3_T 3 := lowSearch s3_B s3_l_2 (by decide +kernel)

def s4_T : Nat := 12463902152801692920
def s4_R : List Nat := [0,1,2,3]
def s4_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s4_B : baseOK s4_T s4_R s4_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s4_s_0 : SliceProp true s4_R s4_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s4_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_1 : SliceProp true s4_R s4_T (21845,4,[1,2,3],false) := mkSlice (w := 0) s4_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s4_s_2 : SliceProp true s4_R s4_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s4_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s4_Z : List SliceD := [(52428,4,[0,2,3],false),(21845,4,[1,2,3],false),(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_Z_ok : ∀ p ∈ s4_Z, SliceProp true s4_R s4_T p := by
  intro p hp
  simp only [s4_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s4_s_0
  · exact s4_s_1
  · exact s4_s_2
set_option maxRecDepth 16384 in
def s4_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(1,[(2,0,1)]),(2,[])]
set_option maxRecDepth 16384 in
def s4_t : Tabs := (s4_C.map (mkCut true s4_Z),[],[[]],[3,4,5,6,7,10,11,13,15],[0,1,2,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_tp : TabsP true s4_R s4_T s4_t := mkTabsP (cutsGood s4_Z_ok (by decide +kernel)) (by decide +kernel)
def s4_PM : List Nat := [8,16,32,64,128,1024,2048,8192,32768]
def s4_QM : List Nat := [1,2,4,256,512,4096,16384]
def s4_C16 := toC16 s4_t.cuts
def s4_K16 := toC16 (s4_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_cfg : DagCfg true s4_R s4_T s4_E s4_t 5 5 127 9 7 128 72624976668147841 9223372036854775807 s4_PM s4_QM s4_C16 s4_K16 := mkDagCfg s4_B s4_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s4_P : List (List Nat) := [[2,1,0,3,6,5,4,7]]
set_option maxRecDepth 16384 in
def s4_d_3 : List (List Nat) := [[0xccc0ccc0ccc0ccc,w5,w3,w1],[w160,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_3 : LevelN true s4_T 3 s4_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s4_P 0 []) s4_cfg (LevelN_nil true s4_T 2) rfl rfl (by decide +kernel)
def s4_x_3 := toC16 s4_d_3
set_option maxRecDepth 16384 in
theorem s4_n_3 : 2 = s4_d_3.length := rfl
set_option maxRecDepth 16384 in
def s4_d_4 : List (List Nat) := [[0xc0c0c0c0c0c0c0c,w5,w3,w1],[w130,w5,w4,w3,w1],[w5,w4,w17,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_4 : LevelN true s4_T 4 s4_d_4 := levelStep_fast (nl := 2) (nx := s4_x_3) (decHints s4_P 8 [0x51043322]) s4_cfg s4_l_3 s4_n_3 rfl (by decide +kernel)
def s4_x_4 := toC16 s4_d_4
set_option maxRecDepth 16384 in
theorem s4_n_4 : 3 = s4_d_4.length := rfl
set_option maxRecDepth 16384 in
def s4_d_5 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_l_5 : LevelN true s4_T 5 s4_d_5 := levelStep_fast (nl := 3) (nx := s4_x_4) (decHints s4_P 11 [0x46672e151e1be0]) s4_cfg s4_l_4 s4_n_4 rfl (by decide +kernel)
def s4_x_5 := toC16 s4_d_5
set_option maxRecDepth 16384 in
theorem s4_n_5 : 1 = s4_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s4_L : LowN true s4_R s4_T 6 := lowSearch s4_B s4_l_5 (by decide +kernel)

def s5_T : Nat := 12298480628364278520
def s5_R : List Nat := [0,1,2,3,4]
def s5_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,2,18)]
set_option maxHeartbeats 0 in
theorem s5_B : baseOK s5_T s5_R s5_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s5_s_0 : SliceProp true s5_R s5_T (16711935,6,[0,1,2,4],false) := mkSlice (w := 0) s5_B s4_B s4_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s5_Z : List SliceD := [(16711935,6,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_Z_ok : ∀ p ∈ s5_Z, SliceProp true s5_R s5_T p := by
  intro p hp
  simp only [s5_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s5_s_0
set_option maxRecDepth 16384 in
def s5_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s5_t : Tabs := (s5_C.map (mkCut true s5_Z),[],[[]],[3,4,5,6,7,9,11,12,13,14,15,18,19,21,23,25,27,29,31],[0,1,2,8,10,16,17,20,22,24,26,28,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_tp : TabsP true s5_R s5_T s5_t := mkTabsP (cutsGood s5_Z_ok (by decide +kernel)) (by decide +kernel)
def s5_PM : List Nat := [8,16,32,64,128,512,2048,4096,8192,16384,32768,262144,524288,2097152,8388608,33554432,134217728,536870912,2147483648]
def s5_QM : List Nat := [1,2,4,256,1024,65536,131072,1048576,4194304,16777216,67108864,268435456,1073741824]
def s5_C16 := toC16 s5_t.cuts
def s5_K16 := toC16 (s5_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_cfg : DagCfg true s5_R s5_T s5_E s5_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s5_PM s5_QM s5_C16 s5_K16 := mkDagCfg s5_B s5_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s5_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s5_d_6 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_l_6 : LevelN true s5_T 6 s5_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s5_P 2 [126944]) s5_cfg (LevelN_nil true s5_T 5) rfl rfl (by decide +kernel)
def s5_x_6 := toC16 s5_d_6
set_option maxRecDepth 16384 in
theorem s5_n_6 : 1 = s5_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s5_L : LowN true s5_R s5_T 7 := lowSearch s5_B s5_l_6 (by decide +kernel)

def s6_T : Nat := 4485090715960753726
def s6_R : List Nat := [0,1,2]
def s6_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s6_B : baseOK s6_T s6_R s6_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s6_s_0 : SliceProp true s6_R s6_T (85,3,[1,2],false) := mkSlice (w := 0) s6_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s6_Z : List SliceD := [(85,3,[1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_Z_ok : ∀ p ∈ s6_Z, SliceProp true s6_R s6_T p := by
  intro p hp
  simp only [s6_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s6_s_0
set_option maxRecDepth 16384 in
def s6_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s6_t : Tabs := (s6_C.map (mkCut true s6_Z),[],[[]],[1,2,3,4,5],[0,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_tp : TabsP true s6_R s6_T s6_t := mkTabsP (cutsGood s6_Z_ok (by decide +kernel)) (by decide +kernel)
def s6_PM : List Nat := [2,4,8,16,32]
def s6_QM : List Nat := [1,64,128]
def s6_C16 := toC16 s6_t.cuts
def s6_K16 := toC16 (s6_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_cfg : DagCfg true s6_R s6_T s6_E s6_t 1 1 7 5 3 8 4681 32767 s6_PM s6_QM s6_C16 s6_K16 := mkDagCfg s6_B s6_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s6_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s6_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_l_3 : LevelN true s6_T 3 s6_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s6_P 2 [480]) s6_cfg (LevelN_nil true s6_T 2) rfl rfl (by decide +kernel)
def s6_x_3 := toC16 s6_d_3
set_option maxRecDepth 16384 in
theorem s6_n_3 : 1 = s6_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s6_L : LowN true s6_R s6_T 4 := lowSearch s6_B s6_l_3 (by decide +kernel)

def s7_T : Nat := 3457128415553531898
def s7_R : List Nat := [0,1,2,3]
def s7_E : List (Nat × Nat × Nat) := [(0,0,1),(1,13,15),(2,0,4),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s7_B : baseOK s7_T s7_R s7_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s7_s_0 : SliceProp true s7_R s7_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s7_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_1 : SliceProp true s7_R s7_T (52428,4,[0,2,3],false) := mkSlice (w := 2) s7_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s7_s_2 : SliceProp true s7_R s7_T (4369,3,[2,3],false) := mkSlice (w := 0) s7_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s7_Z : List SliceD := [(13107,4,[0,2,3],false),(52428,4,[0,2,3],false),(4369,3,[2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_Z_ok : ∀ p ∈ s7_Z, SliceProp true s7_R s7_T p := by
  intro p hp
  simp only [s7_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s7_s_0
  · exact s7_s_1
  · exact s7_s_2
set_option maxRecDepth 16384 in
def s7_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[])]
set_option maxRecDepth 16384 in
def s7_t : Tabs := (s7_C.map (mkCut true s7_Z),[],[[]],[1,3,4,5,6,7,8,9,10,11,13],[0,2,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_tp : TabsP true s7_R s7_T s7_t := mkTabsP (cutsGood s7_Z_ok (by decide +kernel)) (by decide +kernel)
def s7_PM : List Nat := [2,8,16,32,64,128,256,512,1024,2048,8192]
def s7_QM : List Nat := [1,4,4096,16384,32768]
def s7_C16 := toC16 s7_t.cuts
def s7_K16 := toC16 (s7_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_cfg : DagCfg true s7_R s7_T s7_E s7_t 3 3 31 11 5 32 1162219258676257 36028797018963967 s7_PM s7_QM s7_C16 s7_K16 := mkDagCfg s7_B s7_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s7_P : List (List Nat) := [[2,0,1,3,4,5,6]]
set_option maxRecDepth 16384 in
def s7_d_3 : List (List Nat) := [[w5,w4,w17,w54],[0xaafaaafaaafaaafa,w4,w3,w1],[w160,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_3 : LevelN true s7_T 3 s7_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s7_P 0 []) s7_cfg (LevelN_nil true s7_T 2) rfl rfl (by decide +kernel)
def s7_x_3 := toC16 s7_d_3
set_option maxRecDepth 16384 in
theorem s7_n_3 : 3 = s7_d_3.length := rfl
set_option maxRecDepth 16384 in
def s7_d_4 : List (List Nat) := [[w118,w5,w4,w3,w1],[w130,w5,w4,w3,w1],[w5,w4,w17,w3,w1],[w5,w4,w3,w1,w54]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_4 : LevelN true s7_T 4 s7_d_4 := levelStep_fast (nl := 3) (nx := s7_x_3) (decHints s7_P 14 [0x32132112051204]) s7_cfg s7_l_3 s7_n_3 rfl (by decide +kernel)
def s7_x_4 := toC16 s7_d_4
set_option maxRecDepth 16384 in
theorem s7_n_4 : 4 = s7_d_4.length := rfl
set_option maxRecDepth 16384 in
def s7_d_5 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_l_5 : LevelN true s7_T 5 s7_d_5 := levelStep_fast (nl := 4) (nx := s7_x_4) (decHints s7_P 11 [0x436521e12201fe0]) s7_cfg s7_l_4 s7_n_4 rfl (by decide +kernel)
def s7_x_5 := toC16 s7_d_5
set_option maxRecDepth 16384 in
theorem s7_n_5 : 1 = s7_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s7_L : LowN true s7_R s7_T 6 := lowSearch s7_B s7_l_5 (by decide +kernel)

def s8_T : Nat := 264567709162532590
def s8_R : List Nat := [0,1,2,3,4]
def s8_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,16,20),(3,19,27),(4,0,16)]
set_option maxHeartbeats 0 in
theorem s8_B : baseOK s8_T s8_R s8_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s8_s_0 : SliceProp true s8_R s8_T (252645135,6,[0,3,1,4],false) := mkSlice (w := 0) s8_B s7_B s7_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s8_Z : List SliceD := [(252645135,6,[0,3,1,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_Z_ok : ∀ p ∈ s8_Z, SliceProp true s8_R s8_T p := by
  intro p hp
  simp only [s8_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s8_s_0
set_option maxRecDepth 16384 in
def s8_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s8_t : Tabs := (s8_C.map (mkCut true s8_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13,14,15,16,17,19,21,23,24,25],[0,4,8,12,18,20,22,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_tp : TabsP true s8_R s8_T s8_t := mkTabsP (cutsGood s8_Z_ok (by decide +kernel)) (by decide +kernel)
def s8_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192,16384,32768,65536,131072,524288,2097152,8388608,16777216,33554432]
def s8_QM : List Nat := [1,16,256,4096,262144,1048576,4194304,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s8_C16 := toC16 s8_t.cuts
def s8_K16 := toC16 (s8_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_cfg : DagCfg true s8_R s8_T s8_E s8_t 1 1 8191 19 13 8192 (ofL [4504149450301441,144132782409646112,563018681287680,18016597801205764]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s8_PM s8_QM s8_C16 s8_K16 := mkDagCfg s8_B s8_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s8_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s8_d_6 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_l_6 : LevelN true s8_T 6 s8_d_6 := levelStep_fast (nl := 0) (nx := []) (decHints s8_P 2 [126944]) s8_cfg (LevelN_nil true s8_T 5) rfl rfl (by decide +kernel)
def s8_x_6 := toC16 s8_d_6
set_option maxRecDepth 16384 in
theorem s8_n_6 : 1 = s8_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s8_L : LowN true s8_R s8_T 7 := lowSearch s8_B s8_l_6 (by decide +kernel)

def s9_T : Nat := 772379121664133816
def s9_R : List Nat := [0,1,2,3]
def s9_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s9_B : baseOK s9_T s9_R s9_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s9_s_0 : SliceProp true s9_R s9_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s9_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_1 : SliceProp true s9_R s9_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s9_B s6_B s6_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s9_s_2 : SliceProp true s9_R s9_T (255,3,[0,2,1],false) := mkSlice (w := 0) s9_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s9_Z : List SliceD := [(13107,4,[0,2,3],false),(43690,4,[1,2,3],false),(255,3,[0,2,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_Z_ok : ∀ p ∈ s9_Z, SliceProp true s9_R s9_T p := by
  intro p hp
  simp only [s9_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact s9_s_0
  · exact s9_s_1
  · exact s9_s_2
set_option maxRecDepth 16384 in
def s9_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(1,[(1,0,2)]),(2,[])]
set_option maxRecDepth 16384 in
def s9_t : Tabs := (s9_C.map (mkCut true s9_Z),[],[[]],[3,4,5,7,9,11],[0,1,2,6,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_tp : TabsP true s9_R s9_T s9_t := mkTabsP (cutsGood s9_Z_ok (by decide +kernel)) (by decide +kernel)
def s9_PM : List Nat := [8,16,32,128,512,2048]
def s9_QM : List Nat := [1,2,4,64,256,1024,4096,8192,16384,32768]
def s9_C16 := toC16 s9_t.cuts
def s9_K16 := toC16 (s9_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_cfg : DagCfg true s9_R s9_T s9_E s9_t 4 4 1023 6 10 1024 1127000493261825 1152921504606846975 s9_PM s9_QM s9_C16 s9_K16 := mkDagCfg s9_B s9_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s9_P : List (List Nat) := [[1,0,4,2,3,5,6]]
set_option maxRecDepth 16384 in
def s9_d_3 : List (List Nat) := [[w118,w5,w3,w20],[w161,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_3 : LevelN true s9_T 3 s9_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s9_P 0 []) s9_cfg (LevelN_nil true s9_T 2) rfl rfl (by decide +kernel)
def s9_x_3 := toC16 s9_d_3
set_option maxRecDepth 16384 in
theorem s9_n_3 : 2 = s9_d_3.length := rfl
set_option maxRecDepth 16384 in
def s9_d_4 : List (List Nat) := [[w118,w5,w4,w3,w1],[w5,w4,w3,w1,w54],[w5,w3,w1,w20]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_4 : LevelN true s9_T 4 s9_d_4 := levelStep_fast (nl := 2) (nx := s9_x_3) (decHints s9_P 9 [0x112435332]) s9_cfg s9_l_3 s9_n_3 rfl (by decide +kernel)
def s9_x_4 := toC16 s9_d_4
set_option maxRecDepth 16384 in
theorem s9_n_4 : 3 = s9_d_4.length := rfl
set_option maxRecDepth 16384 in
def s9_d_5 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_l_5 : LevelN true s9_T 5 s9_d_5 := levelStep_fast (nl := 3) (nx := s9_x_4) (decHints s9_P 11 [0x42540e163e19e0]) s9_cfg s9_l_4 s9_n_4 rfl (by decide +kernel)
def s9_x_5 := toC16 s9_d_5
set_option maxRecDepth 16384 in
theorem s9_n_5 : 1 = s9_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s9_L : LowN true s9_R s9_T 6 := lowSearch s9_B s9_l_5 (by decide +kernel)

def s10_T : Nat := 182961526633267850
def s10_R : List Nat := [0,1,2,3]
def s10_E : List (Nat × Nat × Nat) := [(0,0,1),(1,5,7),(2,1,5),(3,3,11)]
set_option maxHeartbeats 0 in
theorem s10_B : baseOK s10_T s10_R s10_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s10_Z : List SliceD := []
theorem s10_Z_ok : ∀ p ∈ s10_Z, SliceProp true s10_R s10_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s10_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s10_t : Tabs := (s10_C.map (mkCut true s10_Z),[],[[]],[1,3,7,9],[0,2,4,5,6,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_tp : TabsP true s10_R s10_T s10_t := mkTabsP (cutsGood s10_Z_ok (by decide +kernel)) (by decide +kernel)
def s10_PM : List Nat := [2,8,128,512]
def s10_QM : List Nat := [1,4,16,32,64,256,1024,2048,4096,8192,16384,32768]
def s10_C16 := toC16 s10_t.cuts
def s10_K16 := toC16 (s10_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_cfg : DagCfg true s10_R s10_T s10_E s10_t 0 0 4095 4 12 4096 68736258049 281474976710655 s10_PM s10_QM s10_C16 s10_K16 := mkDagCfg s10_B s10_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s10_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s10_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_l_3 : LevelN true s10_T 3 s10_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s10_P 0 []) s10_cfg (LevelN_nil true s10_T 2) rfl rfl (by decide +kernel)
def s10_x_3 := toC16 s10_d_3
set_option maxRecDepth 16384 in
theorem s10_n_3 : 1 = s10_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s10_L : LowN true s10_R s10_T 4 := lowSearch s10_B s10_l_3 (by decide +kernel)

def s11_T : Nat := 787579002338282222
def s11_R : List Nat := [0,1,2,3]
def s11_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s11_B : baseOK s11_T s11_R s11_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s11_Z : List SliceD := []
theorem s11_Z_ok : ∀ p ∈ s11_Z, SliceProp true s11_R s11_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s11_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s11_t : Tabs := (s11_C.map (mkCut true s11_Z),[],[[]],[1,2,3,5,6,7,9,11],[0,4,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_tp : TabsP true s11_R s11_T s11_t := mkTabsP (cutsGood s11_Z_ok (by decide +kernel)) (by decide +kernel)
def s11_PM : List Nat := [2,4,8,32,64,128,512,2048]
def s11_QM : List Nat := [1,16,256,1024,4096,8192,16384,32768]
def s11_C16 := toC16 s11_t.cuts
def s11_K16 := toC16 (s11_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_cfg : DagCfg true s11_R s11_T s11_E s11_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s11_PM s11_QM s11_C16 s11_K16 := mkDagCfg s11_B s11_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s11_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s11_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_l_3 : LevelN true s11_T 3 s11_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s11_P 0 []) s11_cfg (LevelN_nil true s11_T 2) rfl rfl (by decide +kernel)
def s11_x_3 := toC16 s11_d_3
set_option maxRecDepth 16384 in
theorem s11_n_3 : 1 = s11_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s11_L : LowN true s11_R s11_T 4 := lowSearch s11_B s11_l_3 (by decide +kernel)

def s12_T : Nat := 12172289627275438316
def s12_R : List Nat := [0,1,2,3]
def s12_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s12_B : baseOK s12_T s12_R s12_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s12_Z : List SliceD := []
theorem s12_Z_ok : ∀ p ∈ s12_Z, SliceProp true s12_R s12_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s12_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s12_t : Tabs := (s12_C.map (mkCut true s12_Z),[],[[]],[2,3,5,6,7,11,13,15],[0,1,4,8,9,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_tp : TabsP true s12_R s12_T s12_t := mkTabsP (cutsGood s12_Z_ok (by decide +kernel)) (by decide +kernel)
def s12_PM : List Nat := [4,8,32,64,128,2048,8192,32768]
def s12_QM : List Nat := [1,2,16,256,512,1024,4096,16384]
def s12_C16 := toC16 s12_t.cuts
def s12_K16 := toC16 (s12_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_cfg : DagCfg true s12_R s12_T s12_E s12_t 0 0 255 8 8 256 72340172838076673 18446744073709551615 s12_PM s12_QM s12_C16 s12_K16 := mkDagCfg s12_B s12_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s12_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s12_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_l_3 : LevelN true s12_T 3 s12_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s12_P 0 []) s12_cfg (LevelN_nil true s12_T 2) rfl rfl (by decide +kernel)
def s12_x_3 := toC16 s12_d_3
set_option maxRecDepth 16384 in
theorem s12_n_3 : 1 = s12_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s12_L : LowN true s12_R s12_T 4 := lowSearch s12_B s12_l_3 (by decide +kernel)

def s13_T : Nat := 47526355761944824
def s13_R : List Nat := [0,1,2,3,4]
def s13_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,5,13),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s13_B : baseOK s13_T s13_R s13_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s13_s_0 : SliceProp true s13_R s13_T (858993459,4,[2,0,4,3],false) := mkSlice (w := 0) s13_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_1 : SliceProp true s13_R s13_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_2 : SliceProp true s13_R s13_T (2863311530,4,[1,2,4,3],false) := mkSlice (w := 1) s13_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_3 : SliceProp true s13_R s13_T (808464432,3,[3,4,0],true) := mkSlice (w := 4) s13_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_4 : SliceProp true s13_R s13_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) s13_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s13_s_5 : SliceProp true s13_R s13_T (65280,3,[1,2,0],false) := mkSlice (w := 8) s13_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s13_Z : List SliceD := [(858993459,4,[2,0,4,3],false),(3435973836,4,[0,2,3,4],false),(2863311530,4,[1,2,4,3],false),(808464432,3,[3,4,0],true),(16711935,4,[0,2,1,4],false),(65280,3,[1,2,0],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_Z_ok : ∀ p ∈ s13_Z, SliceProp true s13_R s13_T p := by
  intro p hp
  simp only [s13_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
  · exact s13_s_0
  · exact s13_s_1
  · exact s13_s_2
  · exact s13_s_3
  · exact s13_s_4
  · exact s13_s_5
set_option maxRecDepth 16384 in
def s13_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[])]
set_option maxRecDepth 16384 in
def s13_t : Tabs := (s13_C.map (mkCut true s13_Z),[],[[]],[3,4,5,6,7,11,12,14,15,19,21,23],[0,1,2,8,9,10,13,16,17,18,20,22,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_tp : TabsP true s13_R s13_T s13_t := mkTabsP (cutsGood s13_Z_ok (by decide +kernel)) (by decide +kernel)
def s13_PM : List Nat := [8,16,32,64,128,2048,4096,16384,32768,524288,2097152,8388608]
def s13_QM : List Nat := [1,2,4,256,512,1024,8192,65536,131072,262144,1048576,4194304,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s13_C16 := toC16 s13_t.cuts
def s13_K16 := toC16 (s13_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_cfg : DagCfg true s13_R s13_T s13_E s13_t 6 6 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s13_PM s13_QM s13_C16 s13_K16 := mkDagCfg s13_B s13_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s13_P : List (List Nat) := [[5,2,3,1,4,0,10,9,11,12,8,6,7]]
set_option maxRecDepth 16384 in
def s13_d_5 : List (List Nat) := [[w162,w5,w4,w3,w1,w0],[0xf0f00000f0f0,w5,w4,w3,w1,w0],[w163,w5,w4,w3,w0],[0x2222222222222222,w5,w3,w1,w0],[0x8888888888888888,w5,w3,w1,w0],[w80,w5,w4,w3,w1,w0],[w55,w5,w4,w3,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_5 : LevelN true s13_T 5 s13_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s13_P 27 [0x311335500e100440,0x1144142111e23]) s13_cfg (LevelN_nil true s13_T 4) rfl rfl (by decide +kernel)
def s13_x_5 := toC16 s13_d_5
set_option maxRecDepth 16384 in
theorem s13_n_5 : 7 = s13_d_5.length := rfl
set_option maxRecDepth 16384 in
def s13_d_6 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_l_6 : LevelN true s13_T 6 s13_d_6 := levelStep_fast (nl := 7) (nx := s13_x_5) (decHints s13_P 38 [0x1a00941228573365,0x435353002e210b10,0x2e01b20400]) s13_cfg s13_l_5 s13_n_5 rfl (by decide +kernel)
def s13_x_6 := toC16 s13_d_6
set_option maxRecDepth 16384 in
theorem s13_n_6 : 1 = s13_d_6.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s13_L : LowN true s13_R s13_T 7 := lowSearch s13_B s13_l_6 (by decide +kernel)

def s14_T : Nat := 201539158568338124
def s14_R : List Nat := [0,1,2,3]
def s14_E : List (Nat × Nat × Nat) := [(0,8,9),(1,0,2),(2,9,13),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s14_B : baseOK s14_T s14_R s14_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s14_s_0 : SliceProp true s14_R s14_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s14_B s2_B s2_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s14_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_Z_ok : ∀ p ∈ s14_Z, SliceProp true s14_R s14_T p := by
  intro p hp
  simp only [s14_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s14_s_0
set_option maxRecDepth 16384 in
def s14_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s14_t : Tabs := (s14_C.map (mkCut true s14_Z),[],[[]],[2,3,6,7,9],[0,1,4,5,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_tp : TabsP true s14_R s14_T s14_t := mkTabsP (cutsGood s14_Z_ok (by decide +kernel)) (by decide +kernel)
def s14_PM : List Nat := [4,8,64,128,512]
def s14_QM : List Nat := [1,2,16,32,256,1024,2048,4096,8192,16384,32768]
def s14_C16 := toC16 s14_t.cuts
def s14_K16 := toC16 (s14_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_cfg : DagCfg true s14_R s14_T s14_E s14_t 1 1 2047 5 11 2048 17600780175361 36028797018963967 s14_PM s14_QM s14_C16 s14_K16 := mkDagCfg s14_B s14_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s14_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s14_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_l_4 : LevelN true s14_T 4 s14_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s14_P 2 [2784]) s14_cfg (LevelN_nil true s14_T 3) rfl rfl (by decide +kernel)
def s14_x_4 := toC16 s14_d_4
set_option maxRecDepth 16384 in
theorem s14_n_4 : 1 = s14_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s14_L : LowN true s14_R s14_T 5 := lowSearch s14_B s14_l_4 (by decide +kernel)

def s15_T : Nat := 3093457196460944110
def s15_R : List Nat := [0,1,2,3]
def s15_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,11,15),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s15_B : baseOK s15_T s15_R s15_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s15_Z : List SliceD := []
theorem s15_Z_ok : ∀ p ∈ s15_Z, SliceProp true s15_R s15_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s15_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s15_t : Tabs := (s15_C.map (mkCut true s15_Z),[],[[]],[1,2,3,5,6,7,9,11,13],[0,4,8,10,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_tp : TabsP true s15_R s15_T s15_t := mkTabsP (cutsGood s15_Z_ok (by decide +kernel)) (by decide +kernel)
def s15_PM : List Nat := [2,4,8,32,64,128,512,2048,8192]
def s15_QM : List Nat := [1,16,256,1024,4096,16384,32768]
def s15_C16 := toC16 s15_t.cuts
def s15_K16 := toC16 (s15_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_cfg : DagCfg true s15_R s15_T s15_E s15_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s15_PM s15_QM s15_C16 s15_K16 := mkDagCfg s15_B s15_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s15_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s15_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_l_3 : LevelN true s15_T 3 s15_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s15_P 0 []) s15_cfg (LevelN_nil true s15_T 2) rfl rfl (by decide +kernel)
def s15_x_3 := toC16 s15_d_3
set_option maxRecDepth 16384 in
theorem s15_n_3 : 1 = s15_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s15_L : LowN true s15_R s15_T 4 := lowSearch s15_B s15_l_3 (by decide +kernel)

def s16_T : Nat := 211109453807616750
def s16_R : List Nat := [0,1,2,3]
def s16_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,9,13),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s16_B : baseOK s16_T s16_R s16_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s16_Z : List SliceD := []
theorem s16_Z_ok : ∀ p ∈ s16_Z, SliceProp true s16_R s16_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s16_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s16_t : Tabs := (s16_C.map (mkCut true s16_Z),[],[[]],[1,2,3,5,6,7,9],[0,4,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_tp : TabsP true s16_R s16_T s16_t := mkTabsP (cutsGood s16_Z_ok (by decide +kernel)) (by decide +kernel)
def s16_PM : List Nat := [2,4,8,32,64,128,512]
def s16_QM : List Nat := [1,16,256,1024,2048,4096,8192,16384,32768]
def s16_C16 := toC16 s16_t.cuts
def s16_K16 := toC16 (s16_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_cfg : DagCfg true s16_R s16_T s16_E s16_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s16_PM s16_QM s16_C16 s16_K16 := mkDagCfg s16_B s16_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s16_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s16_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_l_3 : LevelN true s16_T 3 s16_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s16_P 0 []) s16_cfg (LevelN_nil true s16_T 2) rfl rfl (by decide +kernel)
def s16_x_3 := toC16 s16_d_3
set_option maxRecDepth 16384 in
theorem s16_n_3 : 1 = s16_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s16_L : LowN true s16_R s16_T 4 := lowSearch s16_B s16_l_3 (by decide +kernel)

def s17_T : Nat := 211386599457357566
def s17_R : List Nat := [0,1,2,3,4]
def s17_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,18,26),(4,4,20)]
set_option maxHeartbeats 0 in
theorem s17_B : baseOK s17_T s17_R s17_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s17_s_0 : SliceProp true s17_R s17_T (858993459,4,[0,2,3,4],false) := mkSlice (w := 0) s17_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s17_s_1 : SliceProp true s17_R s17_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s17_B s16_B s16_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s17_Z : List SliceD := [(858993459,4,[0,2,3,4],false),(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_Z_ok : ∀ p ∈ s17_Z, SliceProp true s17_R s17_T p := by
  intro p hp
  simp only [s17_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s17_s_0
  · exact s17_s_1
set_option maxRecDepth 16384 in
def s17_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s17_t : Tabs := (s17_C.map (mkCut true s17_Z),[],[[]],[1,2,3,4,5,6,7,9,10,11,12,13,14,15,17,18,19,21,22,23,25],[0,8,16,20,24,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_tp : TabsP true s17_R s17_T s17_t := mkTabsP (cutsGood s17_Z_ok (by decide +kernel)) (by decide +kernel)
def s17_PM : List Nat := [2,4,8,16,32,64,128,512,1024,2048,4096,8192,16384,32768,131072,262144,524288,2097152,4194304,8388608,33554432]
def s17_QM : List Nat := [1,256,65536,1048576,16777216,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s17_C16 := toC16 s17_t.cuts
def s17_K16 := toC16 (s17_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_cfg : DagCfg true s17_R s17_T s17_E s17_t 2 2 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s17_PM s17_QM s17_C16 s17_K16 := mkDagCfg s17_B s17_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s17_P : List (List Nat) := [[0,1]]
set_option maxRecDepth 16384 in
def s17_d_5 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_l_5 : LevelN true s17_T 5 s17_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s17_P 4 [70112]) s17_cfg (LevelN_nil true s17_T 4) rfl rfl (by decide +kernel)
def s17_x_5 := toC16 s17_d_5
set_option maxRecDepth 16384 in
theorem s17_n_5 : 1 = s17_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s17_L : LowN true s17_R s17_T 6 := lowSearch s17_B s17_l_5 (by decide +kernel)

def s18_T : Nat := 3327647950551526958
def s18_R : List Nat := [0,1,2]
def s18_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,2,6)]
set_option maxHeartbeats 0 in
theorem s18_B : baseOK s18_T s18_R s18_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s18_Z : List SliceD := []
theorem s18_Z_ok : ∀ p ∈ s18_Z, SliceProp true s18_R s18_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s18_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s18_t : Tabs := (s18_C.map (mkCut true s18_Z),[],[[]],[1,2,3,5],[0,4,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_tp : TabsP true s18_R s18_T s18_t := mkTabsP (cutsGood s18_Z_ok (by decide +kernel)) (by decide +kernel)
def s18_PM : List Nat := [2,4,8,32]
def s18_QM : List Nat := [1,16,64,128]
def s18_C16 := toC16 s18_t.cuts
def s18_K16 := toC16 (s18_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_cfg : DagCfg true s18_R s18_T s18_E s18_t 0 0 15 4 4 16 4369 65535 s18_PM s18_QM s18_C16 s18_K16 := mkDagCfg s18_B s18_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s18_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s18_d_2 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_l_2 : LevelN true s18_T 2 s18_d_2 := levelStep_fast (nl := 0) (nx := []) (decHints s18_P 0 []) s18_cfg (LevelN_nil true s18_T 1) rfl rfl (by decide +kernel)
def s18_x_2 := toC16 s18_d_2
set_option maxRecDepth 16384 in
theorem s18_n_2 : 1 = s18_d_2.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s18_L : LowN true s18_R s18_T 3 := lowSearch s18_B s18_l_2 (by decide +kernel)

def s19_T : Nat := 776882790012029640
def s19_R : List Nat := [0,1,2,3]
def s19_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s19_B : baseOK s19_T s19_R s19_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s19_s_0 : SliceProp true s19_R s19_T (43690,3,[1,3,2],false) := mkSlice (w := 1) s19_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s19_s_1 : SliceProp true s19_R s19_T (52428,3,[0,2,3],false) := mkSlice (w := 2) s19_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s19_Z : List SliceD := [(43690,3,[1,3,2],false),(52428,3,[0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_Z_ok : ∀ p ∈ s19_Z, SliceProp true s19_R s19_T p := by
  intro p hp
  simp only [s19_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · exact s19_s_0
  · exact s19_s_1
set_option maxRecDepth 16384 in
def s19_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[])]
set_option maxRecDepth 16384 in
def s19_t : Tabs := (s19_C.map (mkCut true s19_Z),[],[[]],[3,6,7,9,11],[0,1,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_tp : TabsP true s19_R s19_T s19_t := mkTabsP (cutsGood s19_Z_ok (by decide +kernel)) (by decide +kernel)
def s19_PM : List Nat := [8,64,128,512,2048]
def s19_QM : List Nat := [1,2,4,16,32,256,1024,4096,8192,16384,32768]
def s19_C16 := toC16 s19_t.cuts
def s19_K16 := toC16 (s19_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_cfg : DagCfg true s19_R s19_T s19_E s19_t 2 2 2047 5 11 2048 17600780175361 36028797018963967 s19_PM s19_QM s19_C16 s19_K16 := mkDagCfg s19_B s19_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s19_P : List (List Nat) := [[0,3,1,2]]
set_option maxRecDepth 16384 in
def s19_d_3 : List (List Nat) := [[0xcc00cc00cc00cc,w5,w3,w1],[0xa0a0a0a0a0a0a0a,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_3 : LevelN true s19_T 3 s19_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s19_P 0 []) s19_cfg (LevelN_nil true s19_T 2) rfl rfl (by decide +kernel)
def s19_x_3 := toC16 s19_d_3
set_option maxRecDepth 16384 in
theorem s19_n_3 : 2 = s19_d_3.length := rfl
set_option maxRecDepth 16384 in
def s19_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_l_4 : LevelN true s19_T 4 s19_d_4 := levelStep_fast (nl := 2) (nx := s19_x_3) (decHints s19_P 4 [12816]) s19_cfg s19_l_3 s19_n_3 rfl (by decide +kernel)
def s19_x_4 := toC16 s19_d_4
set_option maxRecDepth 16384 in
theorem s19_n_4 : 1 = s19_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s19_L : LowN true s19_R s19_T 5 := lowSearch s19_B s19_l_4 (by decide +kernel)

def s20_T : Nat := 768647447918069960
def s20_R : List Nat := [0,1,2,3,4]
def s20_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,21,29),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s20_B : baseOK s20_T s20_R s20_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s20_s_0 : SliceProp true s20_R s20_T (4278255360,5,[0,1,2,4],false) := mkSlice (w := 8) s20_B s19_B s19_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s20_Z : List SliceD := [(4278255360,5,[0,1,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_Z_ok : ∀ p ∈ s20_Z, SliceProp true s20_R s20_T p := by
  intro p hp
  simp only [s20_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s20_s_0
set_option maxRecDepth 16384 in
def s20_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s20_t : Tabs := (s20_C.map (mkCut true s20_Z),[],[[]],[3,6,7,11,14,15,17,19,21,23,25,27],[0,1,2,4,5,8,9,10,12,13,16,18,20,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_tp : TabsP true s20_R s20_T s20_t := mkTabsP (cutsGood s20_Z_ok (by decide +kernel)) (by decide +kernel)
def s20_PM : List Nat := [8,64,128,2048,16384,32768,131072,524288,2097152,8388608,33554432,134217728]
def s20_QM : List Nat := [1,2,4,16,32,256,512,1024,4096,8192,65536,262144,1048576,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s20_C16 := toC16 s20_t.cuts
def s20_K16 := toC16 (s20_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_cfg : DagCfg true s20_R s20_T s20_E s20_t 1 1 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s20_PM s20_QM s20_C16 s20_K16 := mkDagCfg s20_B s20_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s20_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s20_d_5 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_l_5 : LevelN true s20_T 5 s20_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints s20_P 2 [1504]) s20_cfg (LevelN_nil true s20_T 4) rfl rfl (by decide +kernel)
def s20_x_5 := toC16 s20_d_5
set_option maxRecDepth 16384 in
theorem s20_n_5 : 1 = s20_d_5.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s20_L : LowN true s20_R s20_T 6 := lowSearch s20_B s20_l_5 (by decide +kernel)

def s21_T : Nat := 215613122155512574
def s21_R : List Nat := [0,1,2,3]
def s21_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,0,4),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s21_B : baseOK s21_T s21_R s21_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s21_s_0 : SliceProp true s21_R s21_T (3855,3,[0,1,3],false) := mkSlice (w := 0) s21_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s21_Z : List SliceD := [(3855,3,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_Z_ok : ∀ p ∈ s21_Z, SliceProp true s21_R s21_T p := by
  intro p hp
  simp only [s21_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s21_s_0
set_option maxRecDepth 16384 in
def s21_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s21_t : Tabs := (s21_C.map (mkCut true s21_Z),[],[[]],[1,2,3,4,5,6,7,9],[0,8,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_tp : TabsP true s21_R s21_T s21_t := mkTabsP (cutsGood s21_Z_ok (by decide +kernel)) (by decide +kernel)
def s21_PM : List Nat := [2,4,8,16,32,64,128,512]
def s21_QM : List Nat := [1,256,1024,2048,4096,8192,16384,32768]
def s21_C16 := toC16 s21_t.cuts
def s21_K16 := toC16 (s21_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_cfg : DagCfg true s21_R s21_T s21_E s21_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s21_PM s21_QM s21_C16 s21_K16 := mkDagCfg s21_B s21_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s21_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s21_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_l_3 : LevelN true s21_T 3 s21_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s21_P 1 [0]) s21_cfg (LevelN_nil true s21_T 2) rfl rfl (by decide +kernel)
def s21_x_3 := toC16 s21_d_3
set_option maxRecDepth 16384 in
theorem s21_n_3 : 1 = s21_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s21_L : LowN true s21_R s21_T 4 := lowSearch s21_B s21_l_3 (by decide +kernel)

def s22_T : Nat := 283168147373949934
def s22_R : List Nat := [0,1,2,3]
def s22_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s22_B : baseOK s22_T s22_R s22_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s22_s_0 : SliceProp true s22_R s22_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s22_B s6_B s6_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s22_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_Z_ok : ∀ p ∈ s22_Z, SliceProp true s22_R s22_T p := by
  intro p hp
  simp only [s22_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s22_s_0
set_option maxRecDepth 16384 in
def s22_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s22_t : Tabs := (s22_C.map (mkCut true s22_Z),[],[[]],[1,2,3,5,6,7,8,9],[0,4,10,11,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_tp : TabsP true s22_R s22_T s22_t := mkTabsP (cutsGood s22_Z_ok (by decide +kernel)) (by decide +kernel)
def s22_PM : List Nat := [2,4,8,32,64,128,256,512]
def s22_QM : List Nat := [1,16,1024,2048,4096,8192,16384,32768]
def s22_C16 := toC16 s22_t.cuts
def s22_K16 := toC16 (s22_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_cfg : DagCfg true s22_R s22_T s22_E s22_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s22_PM s22_QM s22_C16 s22_K16 := mkDagCfg s22_B s22_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s22_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s22_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_l_4 : LevelN true s22_T 4 s22_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s22_P 2 [1504]) s22_cfg (LevelN_nil true s22_T 3) rfl rfl (by decide +kernel)
def s22_x_4 := toC16 s22_d_4
set_option maxRecDepth 16384 in
theorem s22_n_4 : 1 = s22_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s22_L : LowN true s22_R s22_T 5 := lowSearch s22_B s22_l_4 (by decide +kernel)

def s23_T : Nat := 1880844493789993498
def s23_R : List Nat := [0,1,2]
def s23_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,0,4)]
set_option maxHeartbeats 0 in
theorem s23_B : baseOK s23_T s23_R s23_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s23_s_0 : SliceProp true s23_R s23_T (51,3,[0,2],false) := mkSlice (w := 0) s23_B s0_B s0_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s23_Z : List SliceD := [(51,3,[0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_Z_ok : ∀ p ∈ s23_Z, SliceProp true s23_R s23_T p := by
  intro p hp
  simp only [s23_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s23_s_0
set_option maxRecDepth 16384 in
def s23_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s23_t : Tabs := (s23_C.map (mkCut true s23_Z),[],[[]],[1,3,4],[0,2,5,6,7])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_tp : TabsP true s23_R s23_T s23_t := mkTabsP (cutsGood s23_Z_ok (by decide +kernel)) (by decide +kernel)
def s23_PM : List Nat := [2,8,16]
def s23_QM : List Nat := [1,4,32,64,128]
def s23_C16 := toC16 s23_t.cuts
def s23_K16 := toC16 (s23_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_cfg : DagCfg true s23_R s23_T s23_E s23_t 1 1 31 3 5 32 1057 32767 s23_PM s23_QM s23_C16 s23_K16 := mkDagCfg s23_B s23_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s23_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s23_d_3 : List (List Nat) := [[w5,w4,w3]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_l_3 : LevelN true s23_T 3 s23_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s23_P 2 [480]) s23_cfg (LevelN_nil true s23_T 2) rfl rfl (by decide +kernel)
def s23_x_3 := toC16 s23_d_3
set_option maxRecDepth 16384 in
theorem s23_n_3 : 1 = s23_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s23_L : LowN true s23_R s23_T 4 := lowSearch s23_B s23_l_3 (by decide +kernel)

def s24_T : Nat := 17213583384201326306
def s24_R : List Nat := [0,1,2,3]
def s24_E : List (Nat × Nat × Nat) := [(0,0,1),(1,1,3),(2,2,6),(3,2,10)]
set_option maxHeartbeats 0 in
theorem s24_B : baseOK s24_T s24_R s24_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s24_s_0 : SliceProp true s24_R s24_T (255,3,[2,0,1],false) := mkSlice (w := 0) s24_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s24_Z : List SliceD := [(255,3,[2,0,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_Z_ok : ∀ p ∈ s24_Z, SliceProp true s24_R s24_T p := by
  intro p hp
  simp only [s24_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s24_s_0
set_option maxRecDepth 16384 in
def s24_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s24_t : Tabs := (s24_C.map (mkCut true s24_Z),[],[[]],[1,5,6,7,9,10,11,13,14,15],[0,2,3,4,8,12])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_tp : TabsP true s24_R s24_T s24_t := mkTabsP (cutsGood s24_Z_ok (by decide +kernel)) (by decide +kernel)
def s24_PM : List Nat := [2,32,64,128,512,1024,2048,8192,16384,32768]
def s24_QM : List Nat := [1,4,8,16,256,4096]
def s24_C16 := toC16 s24_t.cuts
def s24_K16 := toC16 (s24_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_cfg : DagCfg true s24_R s24_T s24_E s24_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s24_PM s24_QM s24_C16 s24_K16 := mkDagCfg s24_B s24_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s24_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s24_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_l_3 : LevelN true s24_T 3 s24_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s24_P 1 [0]) s24_cfg (LevelN_nil true s24_T 2) rfl rfl (by decide +kernel)
def s24_x_3 := toC16 s24_d_3
set_option maxRecDepth 16384 in
theorem s24_n_3 : 1 = s24_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s24_L : LowN true s24_R s24_T 4 := lowSearch s24_B s24_l_3 (by decide +kernel)

def s25_T : Nat := 3091586179857352
def s25_R : List Nat := [0,1,2,3,4]
def s25_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,2,6),(3,0,8),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s25_B : baseOK s25_T s25_R s25_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s25_s_0 : SliceProp true s25_R s25_T (858993459,5,[0,3,2,4],false) := mkSlice (w := 0) s25_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_1 : SliceProp true s25_R s25_T (2863311530,5,[1,3,2,4],false) := mkSlice (w := 1) s25_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_2 : SliceProp true s25_R s25_T (50529027,4,[0,3,4],false) := mkSlice (w := 0) s25_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_3 : SliceProp true s25_R s25_T (252645135,6,[0,1,3,4],false) := mkSlice (w := 0) s25_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_4 : SliceProp true s25_R s25_T (572662306,4,[3,2,4],false) := mkSlice (w := 1) s25_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_5 : SliceProp true s25_R s25_T (16711935,5,[0,1,2,4],false) := mkSlice (w := 0) s25_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_6 : SliceProp true s25_R s25_T (65535,4,[3,1,0,2],false) := mkSlice (w := 0) s25_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_7 : SliceProp true s25_R s25_T (21845,3,[2,3,1],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_8 : SliceProp true s25_R s25_T (3855,3,[0,3,1],false) := mkSlice (w := 0) s25_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_9 : SliceProp true s25_R s25_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s25_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s25_s_10 : SliceProp true s25_R s25_T (13369548,3,[0,2,4],false) := mkSlice (w := 2) s25_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s25_Z : List SliceD := [(858993459,5,[0,3,2,4],false),(2863311530,5,[1,3,2,4],false),(50529027,4,[0,3,4],false),(252645135,6,[0,1,3,4],false),(572662306,4,[3,2,4],false),(16711935,5,[0,1,2,4],false),(65535,4,[3,1,0,2],false),(21845,3,[2,3,1],false),(3855,3,[0,3,1],false),(3435973836,4,[0,2,3,4],false),(13369548,3,[0,2,4],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_Z_ok : ∀ p ∈ s25_Z, SliceProp true s25_R s25_T p := by
  intro p hp
  simp only [s25_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s25_s_0
  · exact s25_s_1
  · exact s25_s_2
  · exact s25_s_3
  · exact s25_s_4
  · exact s25_s_5
  · exact s25_s_6
  · exact s25_s_7
  · exact s25_s_8
  · exact s25_s_9
  · exact s25_s_10
set_option maxRecDepth 16384 in
def s25_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,0,2)]),(0,[]),(1,[]),(2,[]),(3,[(1,1,3)]),(3,[(1,2,3)]),(3,[(3,2,3)]),(4,[]),(3,[]),(5,[]),(3,[(2,0,2)]),(6,[]),(7,[]),(8,[]),(9,[]),(3,[(2,0,3)]),(1,[(3,2,3)]),(2,[(0,0,2)]),(4,[(3,1,2)]),(10,[]),(3,[(1,1,3),(0,0,4)]),(3,[(1,1,3),(3,0,4)]),(5,[(2,1,3)])]
set_option maxRecDepth 16384 in
def s25_t : Tabs := (s25_C.map (mkCut true s25_Z),[],[[]],[3,6,7,8,9,11,12,13,14,15,17,19],[0,1,2,4,5,10,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_tp : TabsP true s25_R s25_T s25_t := mkTabsP (cutsGood s25_Z_ok (by decide +kernel)) (by decide +kernel)
def s25_PM : List Nat := [8,64,128,256,512,2048,4096,8192,16384,32768,131072,524288]
def s25_QM : List Nat := [1,2,4,16,32,1024,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s25_C16 := toC16 s25_t.cuts
def s25_K16 := toC16 (s25_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_cfg : DagCfg true s25_R s25_T s25_E s25_t 23 23 1048575 12 20 1048576 (ofL [1099512676353,1099512676353,1099512676353,1099512676353]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975]) s25_PM s25_QM s25_C16 s25_K16 := mkDagCfg s25_B s25_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s25_P : List (List Nat) := [[12,7,3,13,19,14,4,1,9,8,2,5,15,23,25,24],[10,20,21,26,17,32,6,30,27,0,31,29,28,18,16,34],[22,35,36,33,11]]
set_option maxRecDepth 16384 in
def s25_d_4 : List (List Nat) := [[w164,w85,w5,w4,w3],[0x505040405050404,w105,w1,w0,w47],[w165,w105,w4,w1,w0],[w165,w105,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_4 : LevelN true s25_T 4 s25_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s25_P 2 [31595]) s25_cfg (LevelN_nil true s25_T 3) rfl rfl (by decide +kernel)
def s25_x_4 := toC16 s25_d_4
set_option maxRecDepth 16384 in
theorem s25_n_4 : 4 = s25_d_4.length := rfl
set_option maxRecDepth 16384 in
def s25_d_5 : List (List Nat) := [[w166,w5,w3,w1,w0,w14],[w85,w5,w4,w3,w20,w0],[w5,w3,w1,w0,w47,w14],[w164,w5,w4,w3,w1,w0],[w105,w5,w4,w1,w0],[w105,w5,w1,w0,w47],[0x5555444455554444,w3,w1,w0,w47],[w67,w4,w3,w1,w0],[w67,w3,w1,w0,w47],[w5,w4,w3,w1,0xff00ffaaff00ffaa,w0],[w5,w4,w3,w1,w71,w0],[w5,w4,0xf0f0fafaf0f0fafa,w1,w0],[w5,0xccffccccccffcccc,w3,w1,w0],[w5,0xeeeecccceeeecccc,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_5 : LevelN true s25_T 5 s25_d_5 := levelStep_fast (nl := 4) (nx := s25_x_4) (decHints s25_P 63 [0x25662c3b2b5112b1,0xb7b221e4224b8b25,0x9b9b00112e40e17,0x3c01b1155116b6b0,0xe3551550e3552e0,1877]) s25_cfg s25_l_4 s25_n_4 rfl (by decide +kernel)
def s25_x_5 := toC16 s25_d_5
set_option maxRecDepth 16384 in
theorem s25_n_5 : 14 = s25_d_5.length := rfl
set_option maxRecDepth 16384 in
def s25_d_6 : List (List Nat) := [[w162,w5,w4,w3,w1,w0],[w166,w5,w3,w1,w0],[w163,w5,w4,w3,w1,w0],[w85,w5,w4,w3,w1,w0],[0x3333000033330000,w5,w4,w3,w1,w0],[w8,w5,w4,w3,w1,w0],[w5,w4,w3,w1,w20,w0],[w5,w4,w3,w1,w0,w47],[w5,w4,w3,w1,w0,w14],[w5,w3,w1,w0,w47]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_6 : LevelN true s25_T 6 s25_d_6 := levelStep_fast (nl := 14) (nx := s25_x_5) (decHints s25_P 184 [0x1e1b4c1b000e10e0,0xde74e0100ea80ab0,0x5c2b05e25e13e26,0xaa2e0aa1e5b0e11e,0x6c57e0110aa1e0,0x84bbbbb0e81e30e2,0xe41e30e62e0881e0,0x31e17c11e0112e31,0xe14e02e189c8c2e,0x4b86e21e52e23e12,0x3e1cb5122e108b50,0x52e21e31e71e41e2,0xe00b0bebeb1e4db,0x83e0b51512b3b101,0xe010103e6880e00e,0x3b01cae60c155fb2,0xe11e404]) s25_cfg s25_l_5 s25_n_5 rfl (by decide +kernel)
def s25_x_6 := toC16 s25_d_6
set_option maxRecDepth 16384 in
theorem s25_n_6 : 10 = s25_d_6.length := rfl
set_option maxRecDepth 16384 in
def s25_d_7 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_l_7 : LevelN true s25_T 7 s25_d_7 := levelStep_fast (nl := 10) (nx := s25_x_6) (decHints s25_P 30 [0x2ba1ca3ba83e91e1,0xb7abcb7870c1e211,0x8b8fb85e9db4]) s25_cfg s25_l_6 s25_n_6 rfl (by decide +kernel)
def s25_x_7 := toC16 s25_d_7
set_option maxRecDepth 16384 in
theorem s25_n_7 : 1 = s25_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s25_L : LowN true s25_R s25_T 8 := lowSearch s25_B s25_l_7 (by decide +kernel)

def s26_T : Nat := 10000958525046164170
def s26_R : List Nat := [0,1,2,3]
def s26_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s26_B : baseOK s26_T s26_R s26_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s26_Z : List SliceD := []
theorem s26_Z_ok : ∀ p ∈ s26_Z, SliceProp true s26_R s26_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s26_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s26_t : Tabs := (s26_C.map (mkCut true s26_Z),[],[[]],[1,3,6,7,9,11,15],[0,2,4,5,8,10,12,13,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_tp : TabsP true s26_R s26_T s26_t := mkTabsP (cutsGood s26_Z_ok (by decide +kernel)) (by decide +kernel)
def s26_PM : List Nat := [2,8,64,128,512,2048,32768]
def s26_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384]
def s26_C16 := toC16 s26_t.cuts
def s26_K16 := toC16 (s26_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_cfg : DagCfg true s26_R s26_T s26_E s26_t 0 0 511 7 9 512 18049651735527937 9223372036854775807 s26_PM s26_QM s26_C16 s26_K16 := mkDagCfg s26_B s26_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s26_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s26_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_l_3 : LevelN true s26_T 3 s26_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s26_P 0 []) s26_cfg (LevelN_nil true s26_T 2) rfl rfl (by decide +kernel)
def s26_x_3 := toC16 s26_d_3
set_option maxRecDepth 16384 in
theorem s26_n_3 : 1 = s26_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s26_L : LowN true s26_R s26_T 4 := lowSearch s26_B s26_l_3 (by decide +kernel)

def s27_T : Nat := 12460524401540771052
def s27_R : List Nat := [0,1,2,3]
def s27_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s27_B : baseOK s27_T s27_R s27_E = true := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s27_Z : List SliceD := []
theorem s27_Z_ok : ∀ p ∈ s27_Z, SliceProp true s27_R s27_T p := fun _ h => by cases h
set_option maxRecDepth 16384 in
def s27_C : List (Nat × List (Nat × Nat × Nat)) := []
set_option maxRecDepth 16384 in
def s27_t : Tabs := (s27_C.map (mkCut true s27_Z),[],[[]],[2,3,5,6,7,10,11,13,15],[0,1,4,8,9,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_tp : TabsP true s27_R s27_T s27_t := mkTabsP (cutsGood s27_Z_ok (by decide +kernel)) (by decide +kernel)
def s27_PM : List Nat := [4,8,32,64,128,1024,2048,8192,32768]
def s27_QM : List Nat := [1,2,16,256,512,4096,16384]
def s27_C16 := toC16 s27_t.cuts
def s27_K16 := toC16 (s27_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_cfg : DagCfg true s27_R s27_T s27_E s27_t 0 0 127 9 7 128 72624976668147841 9223372036854775807 s27_PM s27_QM s27_C16 s27_K16 := mkDagCfg s27_B s27_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s27_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s27_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_l_3 : LevelN true s27_T 3 s27_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s27_P 0 []) s27_cfg (LevelN_nil true s27_T 2) rfl rfl (by decide +kernel)
def s27_x_3 := toC16 s27_d_3
set_option maxRecDepth 16384 in
theorem s27_n_3 : 1 = s27_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s27_L : LowN true s27_R s27_T 4 := lowSearch s27_B s27_l_3 (by decide +kernel)

def s28_T : Nat := 777445748555516618
def s28_R : List Nat := [0,1,2,3]
def s28_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s28_B : baseOK s28_T s28_R s28_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s28_s_0 : SliceProp true s28_R s28_T (255,3,[1,0,2],false) := mkSlice (w := 0) s28_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s28_Z : List SliceD := [(255,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_Z_ok : ∀ p ∈ s28_Z, SliceProp true s28_R s28_T p := by
  intro p hp
  simp only [s28_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s28_s_0
set_option maxRecDepth 16384 in
def s28_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s28_t : Tabs := (s28_C.map (mkCut true s28_Z),[],[[]],[1,3,6,7,9,11],[0,2,4,5,8,10,12,13,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_tp : TabsP true s28_R s28_T s28_t := mkTabsP (cutsGood s28_Z_ok (by decide +kernel)) (by decide +kernel)
def s28_PM : List Nat := [2,8,64,128,512,2048]
def s28_QM : List Nat := [1,4,16,32,256,1024,4096,8192,16384,32768]
def s28_C16 := toC16 s28_t.cuts
def s28_K16 := toC16 (s28_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_cfg : DagCfg true s28_R s28_T s28_E s28_t 1 1 1023 6 10 1024 1127000493261825 1152921504606846975 s28_PM s28_QM s28_C16 s28_K16 := mkDagCfg s28_B s28_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s28_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s28_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_l_3 : LevelN true s28_T 3 s28_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s28_P 1 [0]) s28_cfg (LevelN_nil true s28_T 2) rfl rfl (by decide +kernel)
def s28_x_3 := toC16 s28_d_3
set_option maxRecDepth 16384 in
theorem s28_n_3 : 1 = s28_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s28_L : LowN true s28_R s28_T 4 := lowSearch s28_B s28_l_3 (by decide +kernel)

def s29_T : Nat := 772590502774622968
def s29_R : List Nat := [0,1,2,3,4]
def s29_E : List (Nat × Nat × Nat) := [(0,2,3),(1,1,3),(2,0,4),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s29_B : baseOK s29_T s29_R s29_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s29_s_0 : SliceProp true s29_R s29_T (13107,4,[0,2,3],false) := mkSlice (w := 0) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_1 : SliceProp true s29_R s29_T (1431655765,4,[2,1,3,4],false) := mkSlice (w := 0) s29_B s10_B s10_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_2 : SliceProp true s29_R s29_T (4042322160,4,[3,4,1,0],true) := mkSlice (w := 4) s29_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_3 : SliceProp true s29_R s29_T (43690,4,[1,2,3],false) := mkSlice (w := 1) s29_B s1_B s1_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_4 : SliceProp true s29_R s29_T (16711935,4,[0,2,1,4],false) := mkSlice (w := 0) s29_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_5 : SliceProp true s29_R s29_T (4278255360,4,[0,1,2,4],false) := mkSlice (w := 8) s29_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_6 : SliceProp true s29_R s29_T (858980352,4,[0,2,3],false) := mkSlice (w := 16) s29_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_7 : SliceProp true s29_R s29_T (8738,3,[2,3],false) := mkSlice (w := 1) s29_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_8 : SliceProp true s29_R s29_T (2863311530,6,[1,4,2,3],false) := mkSlice (w := 1) s29_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_9 : SliceProp true s29_R s29_T (3435973836,4,[0,2,3,4],false) := mkSlice (w := 2) s29_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_10 : SliceProp true s29_R s29_T (1347440720,3,[4,3,1],true) := mkSlice (w := 4) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_11 : SliceProp true s29_R s29_T (4294901760,6,[0,1,2,3],false) := mkSlice (w := 16) s29_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_12 : SliceProp true s29_R s29_T (16711680,3,[0,2,1],false) := mkSlice (w := 16) s29_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_13 : SliceProp true s29_R s29_T (3422604288,3,[0,2,4],false) := mkSlice (w := 10) s29_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_14 : SliceProp true s29_R s29_T (65535,6,[1,0,2,3],false) := mkSlice (w := 0) s29_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem s29_s_15 : SliceProp true s29_R s29_T (65280,3,[1,0,2],false) := mkSlice (w := 8) s29_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s29_Z : List SliceD := [(13107,4,[0,2,3],false),(1431655765,4,[2,1,3,4],false),(4042322160,4,[3,4,1,0],true),(43690,4,[1,2,3],false),(16711935,4,[0,2,1,4],false),(4278255360,4,[0,1,2,4],false),(858980352,4,[0,2,3],false),(8738,3,[2,3],false),(2863311530,6,[1,4,2,3],false),(3435973836,4,[0,2,3,4],false),(1347440720,3,[4,3,1],true),(4294901760,6,[0,1,2,3],false),(16711680,3,[0,2,1],false),(3422604288,3,[0,2,4],false),(65535,6,[1,0,2,3],false),(65280,3,[1,0,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_Z_ok : ∀ p ∈ s29_Z, SliceProp true s29_R s29_T p := by
  intro p hp
  simp only [s29_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact s29_s_0
  · exact s29_s_1
  · exact s29_s_2
  · exact s29_s_3
  · exact s29_s_4
  · exact s29_s_5
  · exact s29_s_6
  · exact s29_s_7
  · exact s29_s_8
  · exact s29_s_9
  · exact s29_s_10
  · exact s29_s_11
  · exact s29_s_12
  · exact s29_s_13
  · exact s29_s_14
  · exact s29_s_15
set_option maxRecDepth 16384 in
def s29_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(6,[(2,0,1)]),(10,[]),(11,[(1,1,3)]),(12,[]),(13,[]),(14,[]),(11,[]),(14,[(0,2,3),(2,1,4)]),(14,[(0,2,3)]),(15,[]),(11,[(2,2,3)]),(14,[(3,2,3)])]
set_option maxRecDepth 16384 in
def s29_t : Tabs := (s29_C.map (mkCut true s29_Z),[],[[]],[3,4,5,6,7,9,11,14,15,19,20,21,23,25,27],[0,1,2,8,10,12,13,16,17,18,22,24,26,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_tp : TabsP true s29_R s29_T s29_t := mkTabsP (cutsGood s29_Z_ok (by decide +kernel)) (by decide +kernel)
def s29_PM : List Nat := [8,16,32,64,128,512,2048,16384,32768,524288,1048576,2097152,8388608,33554432,134217728]
def s29_QM : List Nat := [1,2,4,256,1024,4096,8192,65536,131072,262144,4194304,16777216,67108864,268435456,536870912,1073741824,2147483648]
def s29_C16 := toC16 s29_t.cuts
def s29_K16 := toC16 (s29_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_cfg : DagCfg true s29_R s29_T s29_E s29_t 22 22 131071 15 17 131072 (ofL [2251816993685505,576465150383489280,1125908496842752,288232575191744640]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,32767]) s29_PM s29_QM s29_C16 s29_K16 := mkDagCfg s29_B s29_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s29_P : List (List Nat) := [[7,6,0,2,9,14,11,5,13,4,8,19,15,16,22,1],[21,3,28,24,26,23,18,25,12,27,17,10,20,29]]
set_option maxRecDepth 16384 in
def s29_d_4 : List (List Nat) := [[w167,w4,w3,w20,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_4 : LevelN true s29_T 4 s29_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s29_P 1 [8]) s29_cfg (LevelN_nil true s29_T 3) rfl rfl (by decide +kernel)
def s29_x_4 := toC16 s29_d_4
set_option maxRecDepth 16384 in
theorem s29_n_4 : 1 = s29_d_4.length := rfl
set_option maxRecDepth 16384 in
def s29_d_5 : List (List Nat) := [[w5,w4,w17,w3,w20,w0],[w167,w4,w3,w1,w0],[0x8a8a8a8a8a8a8a8a,w4,w3,w1,w0],[w161,w4,w3,w1,w0],[w5,0xc0f0c0f0c0f0c0f0,w4,w3,w1,w0],[w5,w4,w119,w3,w1,w0],[w5,0xcfcccfcccfcccfcc,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_5 : LevelN true s29_T 5 s29_d_5 := levelStep_fast (nl := 1) (nx := s29_x_4) (decHints s29_P 28 [0x668fb93b4b4b863b,0x12121e600660c0e0,0x1e31e4]) s29_cfg s29_l_4 s29_n_4 rfl (by decide +kernel)
def s29_x_5 := toC16 s29_d_5
set_option maxRecDepth 16384 in
theorem s29_n_5 : 7 = s29_d_5.length := rfl
set_option maxRecDepth 16384 in
def s29_d_6 : List (List Nat) := [[w118,w5,w4,w3,w1,w0],[w130,w5,w4,w3,w1,w0],[0x3030303030303030,w5,w4,w3,w1,w0],[0x3300330033003300,w5,w4,w3,w1,w0],[w5,w4,w17,w3,w1,w0],[w5,w4,w3,w6,w1,w0],[w5,w4,w3,w1,w20,w0],[w5,w4,w3,w1,w54,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_6 : LevelN true s29_T 6 s29_d_6 := levelStep_fast (nl := 7) (nx := s29_x_5) (decHints s29_P 169 [0x63e0b92e54b6b6b7,0xb43e61c0b0b33e56,0xe5b111e80e322337,0x48b042e033730e81,0x2443e02e1977920e,0x19b330e41e011e24,0x90e12592e53e04e,0x3b9242699ab94b09,0x8bb0e933e8788bb9,0x23377912e23234e0,0x443e0cb70e01e10e,0x7eb73bdbdb2e40e7,0x51e61e11e22e1237,0x33220e71e30e733e,529]) s29_cfg s29_l_5 s29_n_5 rfl (by decide +kernel)
def s29_x_6 := toC16 s29_d_6
set_option maxRecDepth 16384 in
theorem s29_n_6 : 8 = s29_d_6.length := rfl
set_option maxRecDepth 16384 in
def s29_d_7 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_l_7 : LevelN true s29_T 7 s29_d_7 := levelStep_fast (nl := 8) (nx := s29_x_6) (decHints s29_P 22 [0xbcb27b28b2eb2dea,0xbab3b2c9b2b2b1e1,0x3e2b1e1]) s29_cfg s29_l_6 s29_n_6 rfl (by decide +kernel)
def s29_x_7 := toC16 s29_d_7
set_option maxRecDepth 16384 in
theorem s29_n_7 : 1 = s29_d_7.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s29_L : LowN true s29_R s29_T 8 := lowSearch s29_B s29_l_7 (by decide +kernel)

def s30_T : Nat := 17213583418561064682
def s30_R : List Nat := [0,1,2,3,4]
def s30_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,2,6),(3,2,10),(4,3,19)]
set_option maxHeartbeats 0 in
theorem s30_B : baseOK s30_T s30_R s30_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s30_s_0 : SliceProp true s30_R s30_T (4294901760,4,[0,1,2,3],false) := mkSlice (w := 16) s30_B s24_B s24_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s30_Z : List SliceD := [(4294901760,4,[0,1,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_Z_ok : ∀ p ∈ s30_Z, SliceProp true s30_R s30_T p := by
  intro p hp
  simp only [s30_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s30_s_0
set_option maxRecDepth 16384 in
def s30_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[(1,2,3)])]
set_option maxRecDepth 16384 in
def s30_t : Tabs := (s30_C.map (mkCut true s30_Z),[],[[]],[1,3,5,6,7,9,10,11,13,14,15,17,21,22,23,25,26,27,29,30,31],[0,2,4,8,12,16,18,19,20,24,28])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_tp : TabsP true s30_R s30_T s30_t := mkTabsP (cutsGood s30_Z_ok (by decide +kernel)) (by decide +kernel)
def s30_PM : List Nat := [2,8,32,64,128,512,1024,2048,8192,16384,32768,131072,2097152,4194304,8388608,33554432,67108864,134217728,536870912,1073741824,2147483648]
def s30_QM : List Nat := [1,4,16,256,4096,65536,262144,524288,1048576,16777216,268435456]
def s30_C16 := toC16 s30_t.cuts
def s30_K16 := toC16 (s30_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_cfg : DagCfg true s30_R s30_T s30_E s30_t 1 1 2047 21 11 2048 (ofL [36046397799139329,1126449931223104,72092795598278658,1100048760960]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,2251799813685247]) s30_PM s30_QM s30_C16 s30_K16 := mkDagCfg s30_B s30_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s30_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s30_d_4 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_l_4 : LevelN true s30_T 4 s30_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s30_P 1 [0]) s30_cfg (LevelN_nil true s30_T 3) rfl rfl (by decide +kernel)
def s30_x_4 := toC16 s30_d_4
set_option maxRecDepth 16384 in
theorem s30_n_4 : 1 = s30_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s30_L : LowN true s30_R s30_T 5 := lowSearch s30_B s30_l_4 (by decide +kernel)

def s31_T : Nat := 3381691970726276846
def s31_R : List Nat := [0,1,2,3]
def s31_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,10,14),(3,6,14)]
set_option maxHeartbeats 0 in
theorem s31_B : baseOK s31_T s31_R s31_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s31_s_0 : SliceProp true s31_R s31_T (65280,3,[0,1,2],false) := mkSlice (w := 8) s31_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s31_Z : List SliceD := [(65280,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_Z_ok : ∀ p ∈ s31_Z, SliceProp true s31_R s31_T p := by
  intro p hp
  simp only [s31_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s31_s_0
set_option maxRecDepth 16384 in
def s31_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s31_t : Tabs := (s31_C.map (mkCut true s31_Z),[],[[]],[1,2,3,5,6,7,9,10,11,13],[0,4,8,12,14,15])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_tp : TabsP true s31_R s31_T s31_t := mkTabsP (cutsGood s31_Z_ok (by decide +kernel)) (by decide +kernel)
def s31_PM : List Nat := [2,4,8,32,64,128,512,1024,2048,8192]
def s31_QM : List Nat := [1,16,256,4096,16384,32768]
def s31_C16 := toC16 s31_t.cuts
def s31_K16 := toC16 (s31_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_cfg : DagCfg true s31_R s31_T s31_E s31_t 1 1 63 10 6 64 18300341342965825 1152921504606846975 s31_PM s31_QM s31_C16 s31_K16 := mkDagCfg s31_B s31_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s31_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s31_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_l_3 : LevelN true s31_T 3 s31_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s31_P 1 [0]) s31_cfg (LevelN_nil true s31_T 2) rfl rfl (by decide +kernel)
def s31_x_3 := toC16 s31_d_3
set_option maxRecDepth 16384 in
theorem s31_n_3 : 1 = s31_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s31_L : LowN true s31_R s31_T 4 := lowSearch s31_B s31_l_3 (by decide +kernel)

def s32_T : Nat := 9838901514780462284
def s32_R : List Nat := [0,1,2,3,4]
def s32_E : List (Nat × Nat × Nat) := [(0,16,17),(1,0,2),(2,17,21),(3,17,25),(4,1,17)]
set_option maxHeartbeats 0 in
theorem s32_B : baseOK s32_T s32_R s32_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s32_s_0 : SliceProp true s32_R s32_T (16711935,4,[1,0,4,2],false) := mkSlice (w := 0) s32_B s26_B s26_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s32_Z : List SliceD := [(16711935,4,[1,0,4,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_Z_ok : ∀ p ∈ s32_Z, SliceProp true s32_R s32_T p := by
  intro p hp
  simp only [s32_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s32_s_0
set_option maxRecDepth 16384 in
def s32_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s32_t : Tabs := (s32_C.map (mkCut true s32_Z),[],[[]],[2,3,6,7,10,11,14,15,17,19,23,27,31],[0,1,4,5,8,9,12,13,16,18,20,21,22,24,25,26,28,29,30])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_tp : TabsP true s32_R s32_T s32_t := mkTabsP (cutsGood s32_Z_ok (by decide +kernel)) (by decide +kernel)
def s32_PM : List Nat := [4,8,64,128,1024,2048,16384,32768,131072,524288,8388608,134217728,2147483648]
def s32_QM : List Nat := [1,2,16,32,256,512,4096,8192,65536,262144,1048576,2097152,4194304,16777216,33554432,67108864,268435456,536870912,1073741824]
def s32_C16 := toC16 s32_t.cuts
def s32_K16 := toC16 (s32_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_cfg : DagCfg true s32_R s32_T s32_E s32_t 1 1 524287 13 19 524288 (ofL [144115462954287105,18014432869285888,2251804108660736,281475513582592]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,127]) s32_PM s32_QM s32_C16 s32_K16 := mkDagCfg s32_B s32_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s32_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s32_d_4 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_l_4 : LevelN true s32_T 4 s32_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s32_P 1 [0]) s32_cfg (LevelN_nil true s32_T 3) rfl rfl (by decide +kernel)
def s32_x_4 := toC16 s32_d_4
set_option maxRecDepth 16384 in
theorem s32_n_4 : 1 = s32_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s32_L : LowN true s32_R s32_T 5 := lowSearch s32_B s32_l_4 (by decide +kernel)

def stop_T : Nat := 6196109759511015424
def stop_R : List Nat := [0,1,2,3,4,5]
def stop_E : List (Nat × Nat × Nat) := [(0,26,27),(1,12,14),(2,8,12),(3,4,12),(4,2,18),(5,0,32)]
set_option maxHeartbeats 0 in
theorem stop_B : baseOK stop_T stop_R stop_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem stop_s_0 : SliceProp true stop_R stop_T (6148914691236517205,7,[4,2,5,1,3],false) := mkSlice (w := 0) stop_B s5_B s5_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_1 : SliceProp true stop_R stop_T (1229782938247303441,6,[4,2,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_2 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,5,1,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_3 : SliceProp true stop_R stop_T (2459565876494606882,6,[2,4,5,3],false) := mkSlice (w := 1) stop_B s9_B s9_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_4 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,1,5,0,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_5 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_6 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,1,5,3,0],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_7 : SliceProp true stop_R stop_T (4294967295,6,[4,2,3,0,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_8 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,1,5,0],false) := mkSlice (w := 24) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_9 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,4,1,5,3],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_10 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,4,5,3,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_11 : SliceProp true stop_R stop_T (71777214294589695,5,[5,4,1,2,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_12 : SliceProp true stop_R stop_T (187647121205930,5,[2,5,1,3],false) := mkSlice (w := 1) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_13 : SliceProp true stop_R stop_T (3689292520605548544,4,[2,5,3,0],false) := mkSlice (w := 16) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_14 : SliceProp true stop_R stop_T (868082074056920076,4,[4,5,0,3],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_15 : SliceProp true stop_R stop_T (4294901760,4,[2,1,0,3],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_16 : SliceProp true stop_R stop_T (4278255360,4,[2,4,1,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_17 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_18 : SliceProp true stop_R stop_T (3674993371882992384,4,[2,4,5,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_19 : SliceProp true stop_R stop_T (14355442858917939,4,[2,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_20 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem stop_s_21 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,3,1,2,4],true) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def stop_Z : List SliceD := [(6148914691236517205,7,[4,2,5,1,3],false),(1229782938247303441,6,[4,2,5,3],false),(17361641481138401520,7,[4,5,1,0,3],false),(2459565876494606882,6,[2,4,5,3],false),(1085102592571150095,7,[4,1,5,0,3],false),(93823560602965,5,[2,5,1,3],false),(18446462603027742720,6,[2,1,5,3,0],false),(4294967295,6,[4,2,3,0,1],false),(18374686483949813760,4,[2,1,5,0],false),(12297829382473034410,8,[2,4,1,5,3],false),(3689348814741910323,8,[2,4,5,3,0],false),(71777214294589695,5,[5,4,1,2,0],false),(187647121205930,5,[2,5,1,3],false),(3689292520605548544,4,[2,5,3,0],false),(868082074056920076,4,[4,5,0,3],false),(4294901760,4,[2,1,0,3],false),(4278255360,4,[2,4,1,0],false),(1085086035472220160,4,[1,5,3,0],false),(3674993371882992384,4,[2,4,5,0],false),(14355442858917939,4,[2,5,4,0],false),(4222189076152335,4,[1,5,4,0],false),(18446744069414584320,5,[0,3,1,2,4],true)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_Z_ok : ∀ p ∈ stop_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [stop_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact stop_s_0
  · exact stop_s_1
  · exact stop_s_2
  · exact stop_s_3
  · exact stop_s_4
  · exact stop_s_5
  · exact stop_s_6
  · exact stop_s_7
  · exact stop_s_8
  · exact stop_s_9
  · exact stop_s_10
  · exact stop_s_11
  · exact stop_s_12
  · exact stop_s_13
  · exact stop_s_14
  · exact stop_s_15
  · exact stop_s_16
  · exact stop_s_17
  · exact stop_s_18
  · exact stop_s_19
  · exact stop_s_20
  · exact stop_s_21
set_option maxRecDepth 16384 in
def stop_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(2,[]),(3,[]),(4,[(0,0,3)]),(2,[(0,0,3)]),(5,[]),(6,[]),(0,[(0,2,4)]),(3,[(0,2,3)]),(1,[(0,2,3)]),(7,[(0,0,3)]),(8,[(1,1,2)]),(0,[(3,2,4)]),(0,[(2,2,4)]),(8,[]),(0,[(1,2,4)]),(1,[(1,2,3)]),(1,[(3,2,3)]),(3,[(3,2,3)]),(1,[(2,2,3)]),(9,[]),(10,[]),(4,[]),(2,[(0,0,4)]),(10,[(0,1,3)]),(4,[(0,0,4)]),(10,[(0,1,3),(1,2,5)]),(7,[]),(10,[(0,1,3),(1,1,3)]),(10,[(0,1,3),(1,1,3),(3,5,6)]),(11,[]),(12,[]),(2,[(1,0,4)]),(3,[(1,1,3)]),(9,[(1,1,4)]),(10,[(1,1,3)]),(0,[(1,0,4),(3,3,5)]),(4,[(1,0,4),(3,1,5)]),(2,[(1,0,4),(3,2,5)]),(6,[(2,0,1)]),(13,[]),(14,[]),(15,[]),(16,[]),(17,[]),(10,[(1,1,3),(3,2,5)]),(10,[(3,1,3)]),(10,[(3,1,3),(1,2,5)]),(2,[(3,0,4)]),(18,[]),(10,[(2,1,3)]),(10,[(2,1,3),(1,2,5)]),(2,[(2,0,4),(1,1,5)]),(9,[(2,1,4)]),(2,[(2,0,4)]),(4,[(2,0,4)]),(9,[(0,3,4)]),(2,[(0,1,4)]),(10,[(0,2,3)]),(4,[(0,2,4)]),(9,[(0,3,4),(1,2,5)]),(9,[(0,3,4),(1,2,5),(1,0,6)]),(19,[]),(2,[(3,1,2)]),(9,[(0,3,4),(1,2,5),(2,0,6)]),(2,[(0,1,4),(1,2,5)]),(20,[]),(10,[(3,2,3)]),(2,[(1,1,4)]),(3,[(1,2,3)]),(9,[(1,3,4)]),(4,[(1,2,4),(0,3,5)]),(2,[(1,1,4),(0,3,5)]),(10,[(1,2,3)]),(4,[(1,2,4)]),(21,[]),(9,[(3,3,4)]),(2,[(3,1,4)]),(10,[(2,2,3)]),(2,[(2,1,4)]),(9,[(2,3,4)]),(4,[(2,2,4)]),(2,[(0,0,1)]),(10,[(0,1,2)]),(4,[(0,0,2)]),(2,[(1,0,1)]),(10,[(1,1,2)]),(10,[(2,1,2)]),(2,[(2,0,1)]),(4,[(2,0,2)]),(10,[(3,1,2)]),(2,[(3,0,1),(1,2,5)]),(0,[(3,0,2),(1,3,5)]),(12,[(1,1,2)]),(2,[(3,0,1)])]
set_option maxRecDepth 16384 in
def stop_t : Tabs := (stop_C.map (mkCut true stop_Z),[],[[]],[12,13,18,19,20,21,22,23,26,28,29,30,32,33,34,35,36,37,38,39,48,50,51,52,53,54,55,56,58,60,62],[0,1,2,3,4,5,6,7,8,9,10,11,14,15,16,17,24,25,27,31,40,41,42,43,44,45,46,47,49,57,59,61,63])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_tp : TabsP true stop_R stop_T stop_t := mkTabsP (cutsGood stop_Z_ok (by decide +kernel)) (by decide +kernel)
def stop_PM : List Nat := [4096,8192,262144,524288,1048576,2097152,4194304,8388608,67108864,268435456,536870912,1073741824,4294967296,8589934592,17179869184,34359738368,68719476736,137438953472,274877906944,549755813888,281474976710656,1125899906842624,2251799813685248,4503599627370496,9007199254740992,18014398509481984,36028797018963968,72057594037927936,288230376151711744,1152921504606846976,4611686018427387904]
def stop_QM : List Nat := [1,2,4,8,16,32,64,128,256,512,1024,2048,16384,32768,65536,131072,16777216,33554432,134217728,2147483648,1099511627776,2199023255552,4398046511104,8796093022208,17592186044416,35184372088832,70368744177664,140737488355328,562949953421312,144115188075855872,576460752303423488,2305843009213693952,9223372036854775808]
def stop_C16 := toC16 stop_t.cuts
def stop_K16 := toC16 (stop_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_cfg : DagCfg true stop_R stop_T stop_E stop_t 96 96 8589934591 31 33 8589934592 (ofL [8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824,68719476744,4398046511616,281474976743424,18014398511579136,134217728,8589934593,549755813952,35184372092928,2251799813947392,144115188092633088,1073741824]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,1152921504606846975,7]) stop_PM stop_QM stop_C16 stop_K16 := mkDagCfg stop_B stop_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def stop_P : List (List Nat) := [[6,15,7,28,44,63,43,42,50,67,45,71,35,87,47,91],[1,77,81,57,41,68,79,59,36,74,25,84,5,4,88,51],[61,21,17,76,0,22,32,11,31,10,18,20,2,3,23,96],[39,9,34,48,52,27,97,16,12,37,78,49,75,69,8,98],[99,46,89,55,54,80,26,40,104,103,101,102,100,90,56,82],[29,70,92,105,106,95,24,85,33,86,30,19,13,53,94,60],[108,107,65,62,64,14,38,72,73,93,66,113,111,116,119,114],[110,117,118,120,58,83,115,109,112]]
set_option maxRecDepth 16384 in
def stop_d_5 : List (List Nat) := [[w168,w8,w1,w11,w0,w2],[w8,w1,w11,w18,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_5 : LevelN true stop_T 5 stop_d_5 := levelStep_fast (nl := 0) (nx := []) (decHints stop_P 0 []) stop_cfg (LevelN_nil true stop_T 4) rfl rfl (by decide +kernel)
def stop_x_5 := toC16 stop_d_5
set_option maxRecDepth 16384 in
theorem stop_n_5 : 2 = stop_d_5.length := rfl
set_option maxRecDepth 16384 in
def stop_d_6 : List (List Nat) := [[0xff00ffff00ff00,w5,w4,w3,w1,w0],[w131,w5,w4,w3,w1,w2],[w8,w3,w1,w11,w0,w2],[w5,w3,w1,w11,w0,w12],[w168,w5,w1,w11,w0,w2],[0x303030003030300,w132,w5,w1,w0,w2],[0x3030000030303030,w5,w133,w1,w0,w2],[0x3030300030303000,w132,w5,w1,w0,w2],[w35,w4,w3,w1,w0,w2],[w5,w133,0xfcfcfffffcfcfcfc,w1,w0,w2],[w5,w1,w11,w18,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_6 : LevelN true stop_T 6 stop_d_6 := levelStep_fast (nl := 2) (nx := stop_x_5) (decHints stop_P 63 [0xec6d6df1ff1f8811,0xe740e53edd4dbdec,0x9b9b3e70e572f4d1,0xf5d5d1e9b779b9b7,0x9b111e7c2d2d1ec0,0x2fbd1e79b779b70e,0x92f770e570e58]) stop_cfg stop_l_5 stop_n_5 rfl (by decide +kernel)
def stop_x_6 := toC16 stop_d_6
set_option maxRecDepth 16384 in
theorem stop_n_6 : 11 = stop_d_6.length := rfl
set_option maxRecDepth 16384 in
def stop_d_7 : List (List Nat) := [[w120,w5,w4,w3,w1,w0,w12],[w120,w63,w5,w4,w3,w1,w0],[w120,w8,w4,w3,w1,w0,w2],[w106,w85,w5,w4,w3,w1,w2],[w63,w8,w4,w3,w1,w0,w2],[w8,w4,w3,w15,w1,w0,w2],[w8,w4,w3,w1,w0,w2,w12],[w5,w4,w3,w28,w1,w14,w2],[w5,w4,w3,w15,w1,w0,w12],[0xffffff00,w5,w4,w3,w1,w0,w2],[0xff00ff00ff00,w5,w4,w3,w1,w0,w2],[0xff00ff00ff0000,w5,w4,w3,w1,w0,w2],[w132,w5,w3,w1,w0,w2],[w36,w4,w3,w1,w0,w2,w12],[w5,w4,w3,0xff000000ff00ff00,w1,w0,w2],[w5,w4,w3,0xff00ff000000ff00,w1,w0,w2],[w5,w4,w3,w45,w1,w0,w2],[w5,w4,w3,w1,0xff00ff00ffffff00,w0,w2],[w5,w4,w3,w1,0xff00ffffff00ff00,w0,w2],[w5,w4,w3,w1,w0,w52,w2],[w5,w4,w3,w1,w0,w2,0xffffffff0000ff00],[w5,w4,w3,w1,w0,w2,0xffffffff00ff0000],[w5,w4,w3,w1,w0,w2,w60],[w5,w133,w3,w1,w0,w2],[w5,w3,w1,w11,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_7 : LevelN true stop_T 7 stop_d_7 := levelStep_fast (nl := 11) (nx := stop_x_6) (decHints stop_P 471 [0x54d441e81e1332e5,0xc2c5efc10e51e11e,0xf110220cccc2c1c1,0x1cc11cc1efc02f02,0x5e0d882e11ebcbd1,0xc011222e12c1c1c1,0xcc0e11e0d1a2fccc,0x40fcc3eec6d2e30f,0xcc2c1ccc1c2c1eec,0xe1022012fcccc2c,0xcd0f13ecd1cd0ecc,0xf5e1cc11c112c5e7,0xd4e10e51f10e0112,0xd5e450f1e51e100b,0xe60f5b5b2d2d0114,0x60f5e22e41d1d2c0,0x3e92e51e01e160f,0xd00e40e51e01e40e,0xea1c1c1e85b5b6d6,0x41ea3e8110e42e10,0xde0fb2fed7d7ded4,0xb72e9b1177f0f5d5,0x11ed7d5d5ded9b79,0x1177ded7ded3e27d,0xe41e25d75d71e25d,0xf5e7c0e61f110e22,0x441e13e4d2f11c2,0x40e13e94e511dc11,0xe63e96e55e00e62e,0xe15e96e5116d1108,0xc5e85e0dc1e10040,0x6d1106e62e11c112,0x1e13e61c1175e811,0x12c3e8bcbc7e01e4,0xe61e41e0441e01c1,0xc1c0ea5e8d7d07d0,0xd5e06e601dcdc662,0xe42c1c422f22f5e9,0xc112c5ead2d1ce05,0x71f79b779b009e11,0x232f32f11e2f771f,0xb01f7781f771e32e,0x1f1170e32e9b7119,0xe5c5e31e10e32ea7,0xf75544dc5e5c40fa,0x1e3f2f667711f791,0x650e350f0e4662e5,385910]) stop_cfg stop_l_6 stop_n_6 rfl (by decide +kernel)
def stop_x_7 := toC16 stop_d_7
set_option maxRecDepth 16384 in
theorem stop_n_7 : 25 = stop_d_7.length := rfl
set_option maxRecDepth 16384 in
def stop_d_8 : List (List Nat) := [[w120,w5,w4,w3,w1,w0,w2],[0xffff0000,w5,w4,w3,w1,w0,w2],[w106,w5,w4,w3,w1,w0,w2],[0xffff00000000,w5,w4,w3,w1,w0,w2],[w85,w5,w4,w3,w1,w0,w2],[w63,w5,w4,w3,w1,w0,w2],[w8,w4,w3,w1,w0,w2],[w5,w4,w3,w28,w1,w0,w2],[w5,w4,w3,w15,w1,w0,w2],[w5,w4,w3,w1,w34,w0,w2],[w5,w4,w3,w1,w0,w14,w2],[w5,w4,w3,w1,w0,w2,w12],[w5,w4,w3,w1,w0,w2,w16]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_8 : LevelN true stop_T 8 stop_d_8 := levelStep_fast (nl := 25) (nx := stop_x_7) (decHints stop_P 618 [0x1efd2cdc5eab5e6b,0x42dc240dc0e32c4,0x5e6b40fae6b0b4d4,0xc4fd9fd2e900feab,0x44d4344dc4dc48c8,0x2e3c8e048c8c33bd,0xe021f21f0e70f0e0,0xe022e013f0e003f0,0xf70f21f00fe3c04f,0xe038c8c31e070f21,0x1e231e00e38c8c31,0x25e3b9c9c1e22d2d,0x3e20e02c20e00f0e,0xf00f01e3b30e223f,0x2e2bcbc01100bc00,0xc11a00fe3bbc0bc0,0x50f2e26a00f2ead,0x22d2d1e22e6dc1dc,0x4b33f4b1e29c9c1e,0x3d3d1e21d1d1e23e,0x2e253f0e243f0e2,0x10bca1fa1f00e4b0,0x2fe4b1e32e2bcbc1,0x1e20e32eaa1f11a0,0xf0e02e4c8e0326e3,0x3e00e231f31f0e80,0xe90f02fe030e063f,0x80f1131f00fe4c2,0x50f2e0431f80f41e,0x35ebb5e7b0e02e40,0xb3341f41f0ea0f0e,0xae7b0e300e320e30,0x41f02febb5e7b11f,0x1e3a0f1141fa0f11,0xdbe9c2e3bd2e31e1,0xc1c2c1c2c04fe5b2,0x2201c2c1c2c1c222,0x2011f40f01ff0f0,0xc0e008fefb0cfe02,0x1f11b0f00b0fb0f1,0xb1fb0fb1fb0f1e0b,0xf030e073f3e00e2,0xe8b1e01dc1dc2e0e,0xf37ecb5e8bf0f03f,0x1d31c0e300fecb83,0x662e9333d342f42f,0xe320e3ab3e393f,0x6e3d0f4466dc0e3,0xf44c1f08fe0c0cfe,0x3e0c1fc1f1c0e0a3,0x3e33e091f0b3f4e3,0x2e2ce1b2e30e20e0,0x6fedb9e1b5b22e1b,0x2d1f11a1edb52f20,0x61d21c2e23d22c2e,0x3e2e0f0d1fad1f,0xb2281f0e235e21e4,0xb5bc3f7e0b01fae0,0xf1110f0afeeb5e0,0xf48c8c420f1110f2,0xf10f20f20f10f10,0x43d0f41e120f20f1,0x1210118c8c3e34d,0xfe1f01e2b4dab421,0xc02e2bcbc110bce1,0xd26d2e25b20038c8,0x2eae1f11a0afe2b2,0x1e11c2e22c238c8c,0x62f2e2d3f118c8c3,0x5e2300]) stop_cfg stop_l_7 stop_n_7 rfl (by decide +kernel)
def stop_x_8 := toC16 stop_d_8
set_option maxRecDepth 16384 in
theorem stop_n_8 : 13 = stop_d_8.length := rfl
set_option maxRecDepth 16384 in
def stop_d_9 : List (List Nat) := [[w5,w4,w3,w1,w0,w2]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_l_9 : LevelN true stop_T 9 stop_d_9 := levelStep_fast (nl := 13) (nx := stop_x_8) (decHints stop_P 31 [0xfeac5e6c01fae6c,0xd3d1d3d1d3d1d3d0,0xf91fe0f1d3d1d3d1,0xf0f4d62fd0f11f40,0x50fbd52f81f]) stop_cfg stop_l_8 stop_n_8 rfl (by decide +kernel)
def stop_x_9 := toC16 stop_d_9
set_option maxRecDepth 16384 in
theorem stop_n_9 : 1 = stop_d_9.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem stop_L : LowN true stop_R stop_T 10 := lowSearch stop_B stop_l_9 (by decide +kernel)

def s33_T : Nat := 12298392341016521388
def s33_R : List Nat := [0,1,2,3]
def s33_E : List (Nat × Nat × Nat) := [(0,4,5),(1,0,2),(2,1,5),(3,1,9)]
set_option maxHeartbeats 0 in
theorem s33_B : baseOK s33_T s33_R s33_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s33_s_0 : SliceProp true s33_R s33_T (255,3,[0,1,2],false) := mkSlice (w := 0) s33_B s3_B s3_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s33_Z : List SliceD := [(255,3,[0,1,2],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_Z_ok : ∀ p ∈ s33_Z, SliceProp true s33_R s33_T p := by
  intro p hp
  simp only [s33_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s33_s_0
set_option maxRecDepth 16384 in
def s33_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s33_t : Tabs := (s33_C.map (mkCut true s33_Z),[],[[]],[2,3,5,7,9,11,13,15],[0,1,4,6,8,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_tp : TabsP true s33_R s33_T s33_t := mkTabsP (cutsGood s33_Z_ok (by decide +kernel)) (by decide +kernel)
def s33_PM : List Nat := [4,8,32,128,512,2048,8192,32768]
def s33_QM : List Nat := [1,2,16,64,256,1024,4096,16384]
def s33_C16 := toC16 s33_t.cuts
def s33_K16 := toC16 (s33_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_cfg : DagCfg true s33_R s33_T s33_E s33_t 1 1 255 8 8 256 72340172838076673 18446744073709551615 s33_PM s33_QM s33_C16 s33_K16 := mkDagCfg s33_B s33_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s33_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s33_d_3 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_l_3 : LevelN true s33_T 3 s33_d_3 := levelStep_fast (nl := 0) (nx := []) (decHints s33_P 1 [0]) s33_cfg (LevelN_nil true s33_T 2) rfl rfl (by decide +kernel)
def s33_x_3 := toC16 s33_d_3
set_option maxRecDepth 16384 in
theorem s33_n_3 : 1 = s33_d_3.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s33_L : LowN true s33_R s33_T 4 := lowSearch s33_B s33_l_3 (by decide +kernel)

def s34_T : Nat := 3039917723274442
def s34_R : List Nat := [0,1,2,3,4]
def s34_E : List (Nat × Nat × Nat) := [(0,0,1),(1,4,6),(2,1,5),(3,1,9),(4,6,22)]
set_option maxHeartbeats 0 in
theorem s34_B : baseOK s34_T s34_R s34_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s34_s_0 : SliceProp true s34_R s34_T (65535,4,[1,0,2,3],false) := mkSlice (w := 0) s34_B s33_B s33_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s34_Z : List SliceD := [(65535,4,[1,0,2,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_Z_ok : ∀ p ∈ s34_Z, SliceProp true s34_R s34_T p := by
  intro p hp
  simp only [s34_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s34_s_0
set_option maxRecDepth 16384 in
def s34_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s34_t : Tabs := (s34_C.map (mkCut true s34_Z),[],[[]],[1,3,6,7,10,11,14,15,17,19],[0,2,4,5,8,9,12,13,16,18,20,21,22,23,24,25,26,27,28,29,30,31])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_tp : TabsP true s34_R s34_T s34_t := mkTabsP (cutsGood s34_Z_ok (by decide +kernel)) (by decide +kernel)
def s34_PM : List Nat := [2,8,64,128,1024,2048,16384,32768,131072,524288]
def s34_QM : List Nat := [1,4,16,32,256,512,4096,8192,65536,262144,1048576,2097152,4194304,8388608,16777216,33554432,67108864,134217728,268435456,536870912,1073741824,2147483648]
def s34_C16 := toC16 s34_t.cuts
def s34_K16 := toC16 (s34_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_cfg : DagCfg true s34_R s34_T s34_E s34_t 1 1 4194303 10 22 4194304 (ofL [17592190238721,1125900175278144,72057611217801216,262144]) (ofL [1152921504606846975,1152921504606846975,1152921504606846975,1099511627775]) s34_PM s34_QM s34_C16 s34_K16 := mkDagCfg s34_B s34_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s34_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s34_d_4 : List (List Nat) := [[w5,w4,w3,w1,w0]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_l_4 : LevelN true s34_T 4 s34_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s34_P 2 [0]) s34_cfg (LevelN_nil true s34_T 3) rfl rfl (by decide +kernel)
def s34_x_4 := toC16 s34_d_4
set_option maxRecDepth 16384 in
theorem s34_n_4 : 1 = s34_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s34_L : LowN true s34_R s34_T 5 := lowSearch s34_B s34_l_4 (by decide +kernel)

def s35_T : Nat := 12389028666517924846
def s35_R : List Nat := [0,1,2,3]
def s35_E : List (Nat × Nat × Nat) := [(0,0,1),(1,0,2),(2,8,12),(3,0,8)]
set_option maxHeartbeats 0 in
theorem s35_B : baseOK s35_T s35_R s35_E = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem s35_s_0 : SliceProp true s35_R s35_T (3855,4,[0,1,3],false) := mkSlice (w := 0) s35_B s1_B s1_L (by decide +kernel)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
def s35_Z : List SliceD := [(3855,4,[0,1,3],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_Z_ok : ∀ p ∈ s35_Z, SliceProp true s35_R s35_T p := by
  intro p hp
  simp only [s35_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst p
  exact s35_s_0
set_option maxRecDepth 16384 in
def s35_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[])]
set_option maxRecDepth 16384 in
def s35_t : Tabs := (s35_C.map (mkCut true s35_Z),[],[[]],[1,2,3,5,6,7,8,9,11,13,15],[0,4,10,12,14])
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_tp : TabsP true s35_R s35_T s35_t := mkTabsP (cutsGood s35_Z_ok (by decide +kernel)) (by decide +kernel)
def s35_PM : List Nat := [2,4,8,32,64,128,256,512,2048,8192,32768]
def s35_QM : List Nat := [1,16,1024,4096,16384]
def s35_C16 := toC16 s35_t.cuts
def s35_K16 := toC16 (s35_t.kws.map mkKwM)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_cfg : DagCfg true s35_R s35_T s35_E s35_t 1 1 31 11 5 32 1162219258676257 36028797018963967 s35_PM s35_QM s35_C16 s35_K16 := mkDagCfg s35_B s35_tp (by decide +kernel)
set_option maxRecDepth 16384 in
def s35_P : List (List Nat) := [[0]]
set_option maxRecDepth 16384 in
def s35_d_4 : List (List Nat) := [[w5,w4,w3,w1]]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_l_4 : LevelN true s35_T 4 s35_d_4 := levelStep_fast (nl := 0) (nx := []) (decHints s35_P 2 [2016]) s35_cfg (LevelN_nil true s35_T 3) rfl rfl (by decide +kernel)
def s35_x_4 := toC16 s35_d_4
set_option maxRecDepth 16384 in
theorem s35_n_4 : 1 = s35_d_4.length := rfl
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem s35_L : LowN true s35_R s35_T 5 := lowSearch s35_B s35_l_4 (by decide +kernel)

def cap_T : Nat := 6196109759511015424
set_option maxHeartbeats 0 in
theorem cap_T64 : cap_T < 2 ^ 64 := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_raw : rawOK cap_T stop_T = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem cap_s_0 : SliceProp true stop_R stop_T (3689348814741910323,8,[2,4,5,3,0],false) := mkSlice (w := 0) stop_B s29_B s29_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_1 : SliceProp true stop_R stop_T (12297829382473034410,8,[2,4,1,5,3],false) := mkSlice (w := 1) stop_B s25_B s25_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_2 : SliceProp true stop_R stop_T (1085102592571150095,7,[4,1,5,0,3],false) := mkSlice (w := 0) stop_B s13_B s13_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_3 : SliceProp true stop_R stop_T (1229782938247303441,6,[4,2,5,3],false) := mkSlice (w := 0) stop_B s4_B s4_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_4 : SliceProp true stop_R stop_T (11574427654092267680,5,[4,5,1,3],false) := mkSlice (w := 5) stop_B s22_B s22_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_5 : SliceProp true stop_R stop_T (93823560602965,5,[2,5,1,3],false) := mkSlice (w := 0) stop_B s14_B s14_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_6 : SliceProp true stop_R stop_T (18374966859414961920,5,[2,4,1,5,0],false) := mkSlice (w := 8) stop_B s34_B s34_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_7 : SliceProp true stop_R stop_T (4278255360,4,[2,4,1,0],false) := mkSlice (w := 8) stop_B s28_B s28_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_8 : SliceProp true stop_R stop_T (4294967295,6,[4,2,3,0,1],false) := mkSlice (w := 0) stop_B s20_B s20_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_9 : SliceProp true stop_R stop_T (18374686483949813760,4,[2,1,5,0],false) := mkSlice (w := 24) stop_B s21_B s21_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_10 : SliceProp true stop_R stop_T (18446462603027742720,6,[2,1,5,3,0],false) := mkSlice (w := 16) stop_B s17_B s17_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_11 : SliceProp true stop_R stop_T (4294901760,4,[2,1,0,3],false) := mkSlice (w := 16) stop_B s31_B s31_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_12 : SliceProp true stop_R stop_T (176609055252640,4,[5,1,3],false) := mkSlice (w := 5) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_13 : SliceProp true stop_R stop_T (2863311530,5,[2,4,1,3],false) := mkSlice (w := 1) stop_B s19_B s19_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_14 : SliceProp true stop_R stop_T (18446744069414584320,5,[0,3,1,2,4],true) := mkSlice (w := 32) stop_B s32_B s32_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_15 : SliceProp true stop_R stop_T (71777214294589695,5,[5,4,1,2,0],false) := mkSlice (w := 0) stop_B s30_B s30_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_16 : SliceProp true stop_R stop_T (3472328296227680304,6,[4,0,3,5],false) := mkSlice (w := 4) stop_B s7_B s7_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_17 : SliceProp true stop_R stop_T (1085102592318504960,4,[3,0,4,1],true) := mkSlice (w := 32) stop_B s26_B s26_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_18 : SliceProp true stop_R stop_T (868082074056920076,4,[4,5,0,3],false) := mkSlice (w := 2) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_19 : SliceProp true stop_R stop_T (4222189076152335,4,[1,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_20 : SliceProp true stop_R stop_T (1085086035472220160,4,[1,5,3,0],false) := mkSlice (w := 16) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_21 : SliceProp true stop_R stop_T (5787213827046133840,5,[4,5,1,3],false) := mkSlice (w := 4) stop_B s35_B s35_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_22 : SliceProp true stop_R stop_T (14355442858917939,4,[2,5,4,0],false) := mkSlice (w := 0) stop_B s27_B s27_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_23 : SliceProp true stop_R stop_T (1426085120,3,[4,2,1],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_24 : SliceProp true stop_R stop_T (88304527626320,4,[5,1,3],false) := mkSlice (w := 4) stop_B s23_B s23_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_25 : SliceProp true stop_R stop_T (17361641481138401520,7,[4,5,1,0,3],false) := mkSlice (w := 4) stop_B s8_B s8_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_26 : SliceProp true stop_R stop_T (12297641735351828480,4,[2,1,5,3],false) := mkSlice (w := 17) stop_B s16_B s16_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_27 : SliceProp true stop_R stop_T (2863267840,3,[2,1,3],false) := mkSlice (w := 17) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_28 : SliceProp true stop_R stop_T (361700864190383365,4,[4,5,1,3],false) := mkSlice (w := 0) stop_B s12_B s12_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_29 : SliceProp true stop_R stop_T (3674937296789962752,3,[2,5,0],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_30 : SliceProp true stop_R stop_T (18764712120593,4,[2,5,3],false) := mkSlice (w := 0) stop_B s2_B s2_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_31 : SliceProp true stop_R stop_T (4278190080,3,[2,1,0],false) := mkSlice (w := 24) stop_B s18_B s18_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_32 : SliceProp true stop_R stop_T (217020518463700992,3,[0,3,4],true) := mkSlice (w := 32) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_33 : SliceProp true stop_R stop_T (13889313184910721216,4,[4,5,0,3],false) := mkSlice (w := 6) stop_B s11_B s11_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_34 : SliceProp true stop_R stop_T (4042322160,4,[4,3,0,1],false) := mkSlice (w := 4) stop_B s15_B s15_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_35 : SliceProp true stop_R stop_T (1224997790627664128,3,[4,2,5],false) := mkSlice (w := 8) stop_B s3_B s3_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_36 : SliceProp true stop_R stop_T (47851476196393130,4,[5,4,1,2],false) := mkSlice (w := 1) stop_B s24_B s24_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_37 : SliceProp true stop_R stop_T (17660905525264,3,[3,5],false) := mkSlice (w := 4) stop_B s0_B s0_L (by decide +kernel)
set_option maxHeartbeats 0 in
theorem cap_s_38 : SliceProp true stop_R stop_T (2694881440,3,[4,3,1],false) := mkSlice (w := 5) stop_B s18_B s18_L (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_Z : List SliceD := [(3689348814741910323,8,[2,4,5,3,0],false),(12297829382473034410,8,[2,4,1,5,3],false),(1085102592571150095,7,[4,1,5,0,3],false),(1229782938247303441,6,[4,2,5,3],false),(11574427654092267680,5,[4,5,1,3],false),(93823560602965,5,[2,5,1,3],false),(18374966859414961920,5,[2,4,1,5,0],false),(4278255360,4,[2,4,1,0],false),(4294967295,6,[4,2,3,0,1],false),(18374686483949813760,4,[2,1,5,0],false),(18446462603027742720,6,[2,1,5,3,0],false),(4294901760,4,[2,1,0,3],false),(176609055252640,4,[5,1,3],false),(2863311530,5,[2,4,1,3],false),(18446744069414584320,5,[0,3,1,2,4],true),(71777214294589695,5,[5,4,1,2,0],false),(3472328296227680304,6,[4,0,3,5],false),(1085102592318504960,4,[3,0,4,1],true),(868082074056920076,4,[4,5,0,3],false),(4222189076152335,4,[1,5,4,0],false),(1085086035472220160,4,[1,5,3,0],false),(5787213827046133840,5,[4,5,1,3],false),(14355442858917939,4,[2,5,4,0],false),(1426085120,3,[4,2,1],false),(88304527626320,4,[5,1,3],false),(17361641481138401520,7,[4,5,1,0,3],false),(12297641735351828480,4,[2,1,5,3],false),(2863267840,3,[2,1,3],false),(361700864190383365,4,[4,5,1,3],false),(3674937296789962752,3,[2,5,0],false),(18764712120593,4,[2,5,3],false),(4278190080,3,[2,1,0],false),(217020518463700992,3,[0,3,4],true),(13889313184910721216,4,[4,5,0,3],false),(4042322160,4,[4,3,0,1],false),(1224997790627664128,3,[4,2,5],false),(47851476196393130,4,[5,4,1,2],false),(17660905525264,3,[3,5],false),(2694881440,3,[4,3,1],false)]
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_Z_ok : ∀ p ∈ cap_Z, SliceProp true stop_R stop_T p := by
  intro p hp
  simp only [cap_Z, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cap_s_0
  · exact cap_s_1
  · exact cap_s_2
  · exact cap_s_3
  · exact cap_s_4
  · exact cap_s_5
  · exact cap_s_6
  · exact cap_s_7
  · exact cap_s_8
  · exact cap_s_9
  · exact cap_s_10
  · exact cap_s_11
  · exact cap_s_12
  · exact cap_s_13
  · exact cap_s_14
  · exact cap_s_15
  · exact cap_s_16
  · exact cap_s_17
  · exact cap_s_18
  · exact cap_s_19
  · exact cap_s_20
  · exact cap_s_21
  · exact cap_s_22
  · exact cap_s_23
  · exact cap_s_24
  · exact cap_s_25
  · exact cap_s_26
  · exact cap_s_27
  · exact cap_s_28
  · exact cap_s_29
  · exact cap_s_30
  · exact cap_s_31
  · exact cap_s_32
  · exact cap_s_33
  · exact cap_s_34
  · exact cap_s_35
  · exact cap_s_36
  · exact cap_s_37
  · exact cap_s_38
set_option maxRecDepth 16384 in
def cap_C : List (Nat × List (Nat × Nat × Nat)) := [(0,[]),(1,[]),(0,[(0,0,4)]),(2,[]),(3,[]),(4,[]),(5,[]),(6,[]),(7,[]),(8,[]),(9,[]),(10,[]),(11,[]),(12,[]),(13,[]),(14,[]),(3,[(0,2,3)]),(15,[]),(0,[(0,0,4),(1,0,2)]),(16,[]),(17,[]),(3,[(1,0,3)]),(2,[(1,0,4)]),(18,[]),(19,[]),(20,[]),(3,[(1,2,3)]),(3,[(0,1,3)]),(21,[]),(3,[(0,1,2)]),(22,[]),(23,[]),(0,[(1,2,3)]),(24,[]),(25,[(1,1,4)]),(24,[(1,0,1)]),(1,[(2,1,4),(0,0,3),(1,2,6)]),(1,[(1,1,4),(0,0,5)]),(3,[(1,0,3),(0,1,4)]),(1,[(1,3,4)]),(1,[(2,1,4),(1,3,4)]),(3,[(1,0,2)]),(1,[(2,1,4)]),(2,[(0,0,3)]),(26,[]),(25,[(0,1,4)]),(25,[(0,1,4),(1,2,5)]),(27,[]),(28,[]),(29,[]),(0,[(0,1,4),(0,2,3),(1,0,6)]),(13,[(1,0,2)]),(30,[]),(16,[(0,0,1)]),(16,[(0,0,1),(2,3,4)]),(31,[]),(1,[(1,1,4)]),(1,[(1,1,3)]),(3,[(1,1,2)]),(1,[(1,0,2),(1,2,3)]),(0,[(1,1,3),(0,0,5)]),(0,[(0,2,3),(1,1,3),(0,0,6)]),(32,[]),(33,[]),(34,[]),(1,[(1,0,2),(1,2,3),(1,3,4)]),(25,[(1,1,2),(0,4,5)]),(0,[(0,0,3),(1,1,3)]),(0,[(1,1,3)]),(1,[(1,0,2)]),(35,[]),(0,[(0,2,4),(0,2,3),(1,0,6)]),(25,[(1,1,2),(1,1,4)]),(1,[(1,0,2),(1,1,4),(1,2,3)]),(1,[(1,0,2),(1,1,4),(1,2,3),(0,4,7)]),(0,[(0,2,3),(1,1,3)]),(0,[(1,1,3),(0,2,5)]),(1,[(1,0,2),(1,2,3),(0,4,6)]),(0,[(0,2,3)]),(36,[(1,2,3)]),(1,[(1,0,2),(1,1,4)]),(0,[(1,1,2)]),(1,[(1,2,4)]),(2,[(0,0,2)]),(1,[(1,1,2)]),(37,[]),(1,[(1,2,3)]),(16,[(1,2,3)]),(1,[(1,1,4),(1,2,3)]),(1,[(1,1,4),(1,2,3),(0,4,6)]),(1,[(1,2,3),(0,4,5)]),(16,[(0,2,3)]),(2,[(2,2,4)]),(1,[(0,0,4)]),(1,[(0,0,4),(1,2,5)]),(1,[(0,0,4),(1,3,5)]),(38,[]),(1,[(1,1,3),(0,4,5)])]
set_option maxRecDepth 16384 in
def cap_cuts : List CutV := cap_C.map (mkCut true cap_Z)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem cap_cuts_ok : ∀ x ∈ cap_cuts, CutP true stop_R stop_T x := cutsGood cap_Z_ok (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_CP : List Nat := [3121,1887,1361,3624,2438,3583,1951,772,1284,3313,776,1917,782,3088,2088,4014,2161,3441,1243,2243,2056,1154,4031,1168,3608,1881,812,2283,2050,1162,1691,774,8254348,15682672,15682657,15710882,15178272,11153555,3723808,12219276,13048352,11488368,15682645,8250965,12186508,13046840,10983968,11153568,16642956,3723552,11153554,12218764,13046802,7189388,16774028,3723540]
set_option maxRecDepth 16384 in
def cap_CH : List Nat := [13042714,13042202,13042708,13043226,13043256,6765664,11151904,6633178,7152660,12016722,12016736,15705811,3985748,16239372,7185948,16771037,16769997,12532832,16211040,8222419,7156429,16741325,15678547,11415763,10891475,8246995,11684384,8246867,15677139,15154259,16742099,12214676,3721760,7289939,13077024,13042720,12982816,16239398,16727136,11149466,7185938,15706778,11951200,8234707,8221645,15678563,12214674,3719445,16239396]
set_option maxRecDepth 16384 in
def cap_H : List (List Nat) := [[4,6,13,10,8,5,12,3,20,19,7,16,11,23,31,14],[49,0,15,24,17,26,9,30,35,1,62,52,29,25,28,33],[21,27,41,1940,51,43,78,34,44,38,2318,55,1948,1991,2692,2369],[60,32,4097,53,63,2350,1863,2401,1731,2332,47,76,1422,1481,4148,2830],[2480,75,85,45,3756,2383,1914,1452,1999,1272,1436,3740,2743,66,2708,68],[46,1213,1487,70,61,3090,2913,99,2862,1503,98,106,115,37,1930,2037],[104,119,117,118,203,207,2988,39,2044,81,101,107,114,122,123,125],[219,2621,3531,48,2992,22,105,121,110,113,116,124,132,144,165,178],[189,206,205,204,224,383,2860,1536,100,102,103,112,111,120,128,130],[137,141,143,155,164,166,177,181,183,188,190,191,192,193,198,195],[194,202,214,365,90,1993,2765,1485,64,1532,3043,108,109,126,127,131],[129,163,77,134,135,140,150,157,159,160,161,151,148,149,170,168],[171,179,180,220,209,196,199,222,225,226,258,288,1227,326,377,397],[1820,1062,156,142,145,136,158,162,152,154,146,147,1005,172,182,184],[186,187,201,208,210,211,212,185,216,200,215,223,1208,2109,227,306],[262,261,255,308,315,289,296,316,333,320,298,290,373,388,404,2147],[4788,3969,2,139,133,138,153,167,173,169,175]]
theorem capStep {D D' : List EntM} (hD : LevelM cap_T D) (hs : List Nat) (h : loopM cap_T cap_cuts D cap_CH cap_CP D' hs = true) : LevelM cap_T D' := loopM_ok cap_T64 cap_raw cap_cuts_ok hD D' hs h
set_option maxRecDepth 16384 in
def cap_WS : List (List Nat) := [[w0,w2,w1,w4,w3,w5,w6,w7,w8,w9,w10,w11,w12,w13,w14,w15],[w16,w17,w19,w21,w18,w22,w20,w23,w25,w24,w26,w27,w29,w30,w28,w31],[w33,w32,w37,w34,w35,w40,w38,w39,w36,w43,w42,w41,w44,w46,w49,w48],[w45,w50,w51,w53,w52,w56,w59,w57,w58,w55,w62,w61,w66,w65,w60,w64],[w47,w70,w69,w68,w54,w73,w72,w78,w79,w63,w76,w77,w71,w74,w67,w75],[w84,w82,w81,w83,w93,w88,w89,w90,w91,w92,w87,w80,w86,w99,w103,w101],[w102,w97,w96,w104,w100,w94,w98,w95,w117,w116,w113,w115,w114,w108,w112,w110],[w111,w107,w109,w129,w128,w125,w126,w127,w121,w123,w124,w122,w159,w156,w158,w157],[w151,w152,w153,w154,w155,w147,w148,w149,w150,w144,w106,w138,w139,w119,w140,w141],[w142,w143,w146,w145,w135,w137,w134,w136,w196,w194,w195,w188,w189,w191,w192,w193],[w186,w187,w179,w181,w131,w190,w183,w184,w85,w180,w172,w173,w174,w175,w182,w177],[w185,w176,w169,w171,w178,w170,0x300ff333333ff,0xfdfcfffcfcfcfcfc,0x5555557755557777,0x5555575755557777,0x5555777755007700,0xff55ffffff44ffcc,0xf555fffff000f000,0xd0d0f0f0c0c0c0c0,0x5577000077770000,0xffffff0055ff0000],[0xfffcff00cccccc00,0xfffffc00cccccc00,0xff00ff5fff5fff,0xff0fff00ffffff,0xffffff0000ff00,0x5500ff0000000000,0x555555ff55ff55ff,0x5555ff005555ff00,0xff55ffffff00ff00,0xffffffff5500ff00,0x5555ffff55ffffff,0x5577557777777777,0xffffffff55ff0000,0xaaaaa8a8aaaa8888,0xaaaaaa88aaaa8888,0xfffcffccf0f00000],[0xfffff000ccccc000,0xffffff00f0f00000,0xfcfcfcfcfcfcfc00,0xfff0ff00f0f0f000,0xfcfcfc00cccccc00,0xffccf0c0ccccc0c0,0xfaf8faf8f8f8f8f8,0xfffff000fffff,0xff33ff00ff33ff,0xffffff00000000,0xa8a8a8a888888888,0xaa88aa8888888888,0xaaaa0000aa000000,0xaaaaaa00aa00aa00,0xaaaaaaaaa000a000,0xaaaaaaaaaa000000],[0xfafafafafaf0faf0,0xaaaaaaaaaaa0aaa0,0xaaaaaaaaaaaaaa00,0xf0a0f0a0f000f000,0xf0f0f000f000f000,0xf0f0f0c0f0f0f0c0,0xfaaafaaaf000f000,0xfaf0faf0aa00aa00,0xff00f000ff000000,0xff00ff00a000a000,0xffffff00fffff000,0xffccffccffcc0000,0xffccffccffcccccc,0xfff0f0f0ff000000,0xfff0fff0fff00000,0xfffcffccfffcffcc],[0xffff0000f0000000,0xfffff000f000f000,0xfffff0f0ff00f000,0xffffff00fff0ff00,0xffffffccff00ff00,0xffffffccffccffcc,0xfffffff0ff00ff00,0xfffffffffcfccccc,0xffffffffff00cc00,0xffffffffff00f000,0xffffffffffcc0000,0xffffffffffcccccc,0xfffffffffff00000,0xfffffffffff0ff00,0xfcfc0000cccc0000,0xfffffcfcffffcccc],[0xffcccccccccccccc,0xffffffccffffcccc,0xff00000000000000,0xff00cc00ff00cc00,0xffa0ffa0ffa0ffa0,0xffffa0a0ffffa0a0,0xffffaaaaffff0000,0xffffcccc00000000,0xffffffffa0a0a0a0]]
def cap_d_3 : List EntM := decD cap_WS 512 3 [0x2073a02c]
set_option maxHeartbeats 0 in
theorem cap_l_3 : LevelM cap_T cap_d_3 := capStep (LevelM_nil cap_T) (decHints cap_H 0 []) (by decide +kernel)
def cap_d_4 : List EntM := decD cap_WS 512 4 [0x8021d0c82c,0x3402071082c,0x802071282c,0x2002071282c,0x87a074c82c,0x8021d0502c,0x6002070502c,0xd802070502c,0x87a070502c,0x20e039d1]
set_option maxHeartbeats 0 in
theorem cap_l_4 : LevelM cap_T cap_d_4 := capStep cap_l_3 (decHints cap_H 2 [0xf1ff1f]) (by decide +kernel)
def cap_d_5_0 : List EntM := decD cap_WS 512 5 [0x10040e0a05978,0x100426040c82c,0x103c02070c82c,0x68040a041082c,0x100406071082c,0x10040a041282c,0x40040a041282c,0x10f40a044c82c,0x100426040502c,0xc0040a040502c,0x10f40a040502c,0x1004065f0502c,0x10040e120502c,0x10040e1c0502c,0x103c02070502c]
set_option maxHeartbeats 0 in
theorem cap_l_5_0 : LevelM cap_T cap_d_5_0 := capStep cap_l_4 (decHints cap_H 12 [0xfd4fc1fc1ff1f02f,0x3f52f02f52fe4ff2,62715]) (by decide +kernel)
def cap_d_5_1 : List EntM := decD cap_WS 512 5 [0x680802070502c,0x682002070502c,0x10042a030502c,0x8021d0482d,0x6002070482d,0xd802070482d,0x87a070482d,0x87a074d02d,0x802074d82d,0x8021d0d02d,0x8027d0302d,0x8020e0e865,0x34020e03885,0x200203039d1,0x8020e03895]
set_option maxHeartbeats 0 in
theorem cap_l_5_1 : LevelM cap_T cap_d_5_1 := capStep cap_l_4 (decHints cap_H 13 [0xf52ff4ff2fc1fd4f,0x1ff1ff1fe4f02fb3,0xd4f03fc]) (by decide +kernel)
def cap_d_5_2 : List EntM := decD cap_WS 512 5 [0x20020e03895,0x8020e0e829,0x60020e03829,0xd8020e03829,0x8920c24029]
set_option maxHeartbeats 0 in
theorem cap_l_5_2 : LevelM cap_T cap_d_5_2 := capStep cap_l_4 (decHints cap_H 5 [0xb3f03f52ff4ff2f]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_5 : List EntM := (cap_d_5_0 ++ (cap_d_5_1 ++ cap_d_5_2))
set_option maxRecDepth 16384 in
theorem cap_l_5 : LevelM cap_T cap_d_5 := (LevelM_append cap_l_5_0 (LevelM_append cap_l_5_1 cap_l_5_2))
def cap_d_6_0 : List EntM := decD cap_WS 512 6 [0x200814080a05978,0x10040e0905979,0x10040607032dd,0x20080c080a05944,0x4004060625181,0x1004060905981,0x1004061405981,0x10040e0605a71,0x100406070a1a5,0x10040e06058dd,0x40040e06058dd,0x10041c07030dd,0x40041c07030dd,0x40607030dd,0x10040607030dd]
set_option maxHeartbeats 0 in
theorem cap_l_6_0 : LevelM cap_T cap_d_6_0 := capStep cap_l_5 (decHints cap_H 14 [0xff1f62fc3ff1f07f,0xdf85801efd17df17,0x5b8fb517df707]) (by decide +kernel)
def cap_d_6_1 : List EntM := decD cap_WS 512 6 [0x40040607030dd,0x10040a0404985,0x1004060703185,0x2078040a040c82c,0x20080c0a041082c,0x20081424040502c,0x2078040a040502c,0xd010040a040502c,0xd040040a040502c,0x2008bc06040502c,0x20080c0e050502c,0x20083006050502c,0x20080c1c070502c,0x100406070502c,0x80100406070502c]
set_option maxHeartbeats 0 in
theorem cap_l_6_1 : LevelM cap_T cap_d_6_1 := capStep cap_l_5 (decHints cap_H 29 [0xff2fe4fc1fd4f81f,0x3ff4f02f05f03fd3,0xd3f12f13f52ff2fe,0xf1fd17df0b12f12f,0xf05f15f0b745df0b,0x13fe4fe3]) (by decide +kernel)
def cap_d_6_2 : List EntM := decD cap_WS 512 6 [0x100426040482d,0xc0040a040482d,0x10f40a040482d,0x1004065f0482d,0x10040e120482d,0x10040e1c0482d,0x103c02070482d,0x680802070482d,0x682002070482d,0x10042a030482d,0x10f40a044d02d,0x10040a044d82d,0x100426040d02d,0x103c02070d02d,0x1004065f0a02d]
set_option maxHeartbeats 0 in
theorem cap_l_6_2 : LevelM cap_T cap_d_6_2 := capStep cap_l_5 (decHints cap_H 21 [0xf07f62f03f72f02f,0x3f15f82fd3f72f17,0x25f12f13fe3f05ff,0xd4f23fc1fc3fb3f]) (by decide +kernel)
def cap_d_6_3 : List EntM := decD cap_WS 512 6 [0x103c02070a02d,0x10042a030a02d,0x103c025f0302d,0x10041c1d0302d,0x1004061d0302d,0x103c021d0302d,0x8021d0302d,0x103c022d0302d,0x2300406070302d,0x1004d4070302d,0x100484070302d,0x400484070302d,0x103c40070302d,0x10f402070302d,0x112c02070302d]
set_option maxHeartbeats 0 in
theorem cap_l_6_3 : LevelM cap_T cap_d_6_3 := capStep cap_l_5 (decHints cap_H 16 [0x1ef23f91f33ffbfb,0x91ff07dffbf3f580,0xf593dffb62ffb91f,145]) (by decide +kernel)
def cap_d_6_4 : List EntM := decD cap_WS 512 6 [0x118802070302d,0x10d402070302d,0x115402070302d,0x6002070302d,0xd802070302d,0x87a070302d,0x103c02150302d,0x680802150302d,0x682002150302d,0x100406641d98d,0x10041c1302065,0x400802030e865,0x4008020316865,0x103c020e03865,0x1098020303865]
set_option maxHeartbeats 0 in
theorem cap_l_6_4 : LevelM cap_T cap_d_6_4 := capStep cap_l_5 (decHints cap_H 20 [0x2f5801ef91f593df,0x1effb882f88bfb7,0xf2ccdf33ffb25f68,0xd4f04f04fc1]) (by decide +kernel)
def cap_d_6_5 : List EntM := decD cap_WS 512 6 [0x10f0020303865,0x10042a0c01865,0x10042a0c019f9,0x1098020303a75,0x85418030510d,0x68041c0502085,0x100406641d885,0x100406070b085,0x1004060e03885,0x6820020303885,0x8820020303885,0x4008020332085,0x10040607021d1,0x10041c0502095,0x40041c0502095]
set_option maxHeartbeats 0 in
theorem cap_l_6_5 : LevelM cap_T cap_d_6_5 := capStep cap_l_5 (decHints cap_H 17 [0xf0e4f43f0f2f43f0,0xf4f37f27f0db0043,0x52f35f]) (by decide +kernel)
def cap_d_6_6 : List EntM := decD cap_WS 512 6 [0x4004060702895,0x4008020303895,0x20020303895,0x40080203039fd,0x20020303995,0x4008020303a79,0x10041c1302029,0xc0041c0502029,0x100406644f829,0x100406b850029,0x10041c0709029,0x1004184802829,0x1124180302829,0xc004180302829,0x17004180302829]
set_option maxHeartbeats 0 in
theorem cap_l_6_6 : LevelM cap_T cap_d_6_6 := capStep cap_l_5 (decHints cap_H 14 [0x20f0595df35f037f,0xdf03f45f02f785df,0xd3f45f8d2cc]) (by decide +kernel)
def cap_d_6_7 : List EntM := decD cap_WS 512 6 [0x100406071f029,0x10041c070e029,0x400802030e829,0x4008020316829,0x103c020e03829,0x6808020e03829,0x6820020e03829,0x1098020303829,0x10f0020303829,0xc020020303829,0x1b020020303829,0x10042a0307029,0x10042a0c24029,0x10045e0c01829,0x1054920c01829]
set_option maxHeartbeats 0 in
theorem cap_l_6_7 : LevelM cap_T cap_d_6_7 := capStep cap_l_5 (decHints cap_H 21 [0x5f57f57f15f47f0,0x13f35f43fe3f37f,0xf047f27ff83df45f,0x14f14f12f230d]) (by decide +kernel)
def cap_d_6_8 : List EntM := decD cap_WS 512 6 [0x1005000c01829,0x10042a0c01829,0x180042a0c01829,0x8020e0e826,0x60020e03826,0xd8020e03826,0x8920c24026,0x8020e0e86a,0x8027d0701a]
set_option maxHeartbeats 0 in
theorem cap_l_6_8 : LevelM cap_T cap_d_6_8 := capStep cap_l_5 (decHints cap_H 10 [0xf47f72f45ff3f57f,0x33f23f04f14f82]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_6 : List EntM := (((cap_d_6_0 ++ cap_d_6_1) ++ (cap_d_6_2 ++ cap_d_6_3)) ++ ((cap_d_6_4 ++ cap_d_6_5) ++ (cap_d_6_6 ++ (cap_d_6_7 ++ cap_d_6_8))))
set_option maxRecDepth 16384 in
theorem cap_l_6 : LevelM cap_T cap_d_6 := (LevelM_append (LevelM_append (LevelM_append cap_l_6_0 cap_l_6_1) (LevelM_append cap_l_6_2 cap_l_6_3)) (LevelM_append (LevelM_append cap_l_6_4 cap_l_6_5) (LevelM_append cap_l_6_6 (LevelM_append cap_l_6_7 cap_l_6_8))))
def cap_d_7_0 : List EntM := decD cap_WS 512 7 [0x200814080905979,0x10040e0605979,0x20080c0a0403285,0x20080c0e0403285,0x200830060503289,0x200854180303289,0x20080c0a0404a05,0x1e01004060403205,0x200830060504a8d,0x80080c080625145,0x20080c080641145,0x20080c080905945,0x20080c081405945,0x207804080605945,0x20080c0e0605981]
set_option maxHeartbeats 0 in
theorem cap_l_7_0 : LevelM cap_T cap_d_7_0 := capStep cap_l_6 (decHints cap_H 27 [0x69f8f1fc1f45f8cf,0x1ef8867f79f8869f,0xe01efc5edfc1f3e0,0xf89ff2f47fb77df5,0x8bb77df877f899]) (by decide +kernel)
def cap_d_7_1 : List EntM := decD cap_WS 512 7 [0x1004060605981,0x801004060605981,0x20080c0e0605a91,0x200814080605a71,0x80085c0a0605929,0x80c0e0605929,0x20080c0e0605929,0x80080c0e0605929,0x20080c0e0605a09,0x20080c0a040a1a5,0x8010040607031a5,0x20080c0a040a0d1,0x8010040607030d1,0x20080c0a0404a0d,0x2008140806058dd]
set_option maxHeartbeats 0 in
theorem cap_l_7_1 : LevelM cap_T cap_d_7_1 := capStep cap_l_6 (decHints cap_H 44 [0x1ef8b3e01eff40df,0xfb77df8bb77df3e0,0x1ef8b3e01eff4f69,0xfb52fb77dfe4f6e0,0x567df7b8e34df60f,0xf0e8b7e01effbb3f,0x7e01efb77df85b69,0xdfb77df8b81fe4f8,0x802f02f7e01efe36,0x3f246dfd69df]) (by decide +kernel)
def cap_d_7_2 : List EntM := decD cap_WS 512 7 [0x8008140806058dd,0x2008380a04030dd,0x8008380a04030dd,0x80c0a04030dd,0x20080c0a04030dd,0x80080c0a04030dd,0x200814080605985,0x2008380a0403185,0x20080c0a0403185,0x10040a0403185,0x401018380a040502c,0x20080c0a040502c,0x10020080c0a040502c,0x20081424040482d,0x2078040a040482d]
set_option maxHeartbeats 0 in
theorem cap_l_7_2 : LevelM cap_T cap_d_7_2 := capStep cap_l_6 (decHints cap_H 53 [0xf7beb6df17f07ffb,0x15f8bcb5beb6dfd3,0x5f066dfcb8e01ef,0x9d2b8246dfe3f81f,0xf2b13f246df12f7b,0xfb77df0b23f04f43,0xb0b5a5df0bf1ff2,0x82f0bb75df27f33f,0xfc3f37f72f25f62f,0x2f35f87f82f57f14,6]) (by decide +kernel)
def cap_d_7_3 : List EntM := decD cap_WS 512 7 [0xd010040a040482d,0x23010040a040482d,0xd040040a040482d,0x2008bc06040482d,0x20080c0e050482d,0x20083006050482d,0x8010042e050482d,0x20080c1c070482d,0x100406070482d,0x80100406070482d,0x2078040a040d02d,0x2078040a040a02d,0x2008bc06040a02d,0x20080c0e050a02d,0x20083006050a02d]
set_option maxHeartbeats 0 in
theorem cap_l_7_3 : LevelM cap_T cap_d_7_3 := capStep cap_l_6 (decHints cap_H 36 [0xfc3fa9f13f25f97f,0x4f55f33f14f23f55,0xbc1ff4f43f0b55f0,0x97f5b87f9cf0b0b5,0x65f37fa9f0b27f0b,0x4f824f875ff3fa7f,2]) (by decide +kernel)
def cap_d_7_4 : List EntM := decD cap_WS 512 7 [0x20080c1c070a02d,0x100406070a02d,0x80100406070a02d,0x20780426040302d,0x100426040302d,0x2078800a040302d,0x21e8040a040302d,0x2258040a040302d,0x21a8040a040302d,0x22a8040a040302d,0xc0040a040302d,0x10f40a040302d,0x2078045e040302d,0xd010045e040302d,0xd040045e040302d]
set_option maxHeartbeats 0 in
theorem cap_l_7_4 : LevelM cap_T cap_d_7_4 := capStep cap_l_6 (decHints cap_H 57 [0xb0b81f852f0b24f,0xb7fa7f8881f75ffb,0x82b35f83e01ef91f,0xcb79f45f885f891f,0x83f3dff001efc7f8,0xdf9b3e01efe7fd7f,0xf8cbf7f82b57f3f5,0x67f82bacf9b4e01e,0x34feb6df8b95f8cb,0xa5feb6df]) (by decide +kernel)
def cap_d_7_5 : List EntM := decD cap_WS 512 7 [0x1004065f0302d,0x801004065f0302d,0x10040e120302d,0x20080c70050302d,0x2078040e050302d,0x20780418050302d,0xd0100418050302d,0xd0400418050302d,0xd040042e050302d,0x11040042e050302d,0x10040e1c0302d,0x20080c0e380302d,0x20080c0e270302d,0x80080c0e270302d,0x20080c0e160302d]
set_option maxHeartbeats 0 in
theorem cap_l_7_5 : LevelM cap_T cap_d_7_5 := capStep cap_l_6 (decHints cap_H 47 [0x99f8b47f69f8b88b,0x9f3e01ef8889f88b,0xbfbf7f88c7f14f6,0xffb8b75dfbf3dffb,0x69dfa5f34fcb2b95,0x88bb9f9cf69f8b8b,0x3dffb08fd9ffbc9f,0xe9fbcfbf]) (by decide +kernel)
def cap_d_7_6 : List EntM := decD cap_WS 512 7 [0x2078041c070302d,0xd010041c070302d,0xd040041c070302d,0x20089006070302d,0x20088006070302d,0x22380406070302d,0x20780406070302d,0xd0100406070302d,0x230100406070302d,0x110100406070302d,0x390100406070302d,0xd0400406070302d,0x110400406070302d,0x680406070302d,0x103c02070302d]
set_option maxHeartbeats 0 in
theorem cap_l_7_6 : LevelM cap_T cap_d_7_6 := capStep cap_l_6 (decHints cap_H 60 [0x4f17f60f8bf9f95f,0xd67dfd7fa5fd3f83,0xf0b85fe7f0bd87df,0x8b0af0b60f0b3f8d,0xb0b12f0b05fbfcdf,0xdf0bd87df8bfcdf0,0xf8df80b81fe3fbfc,0x9df15f5b8b88b0b3,0xe01efbfcdf0e5bc2,0x5fa40df87fb3f8b3,0x67df28f18ffb69f6,141]) (by decide +kernel)
def cap_d_7_7 : List EntM := decD cap_WS 512 7 [0x80103c02070302d,0x680802070302d,0x682002070302d,0x10042a030302d,0x8010042a030302d,0x200814240404a11,0x100c0a0404a95,0x801004060703215,0x100406750218d,0x100406051d98d,0x1004180302ae5,0x20080c5a1302065,0x801004061302065,0x5201004061302065,0x2078041c0502065]
set_option maxHeartbeats 0 in
theorem cap_l_7_7 : LevelM cap_T cap_d_7_7 := capStep cap_l_6 (decHints cap_H 66 [0xf6e01ef885ffb75f,0x29df97f803f7e01e,0xfb8bfcdffb869f8c,0xdf8a9f807f7e01ef,0x2b88bfcdffb88c29,0xb95f8b55f69f8b8b,0x1567dfa5f24f34f8,0xf2502fdfdb176df2,0xfccf3b4bdc2202dd,0x38fdc1af2bdb06ed,0xf3f48f58f4c48f]) (by decide +kernel)
def cap_d_7_8 : List EntM := decD cap_WS 512 7 [0x213004060502065,0x21e004060502065,0x1801004060502065,0x5201004060502065,0x1004061d02065,0x1004062d02065,0x215004060702065,0x1004061602865,0x1004180302865,0x80103c020303865,0x10041803029f9,0x213004060502275,0x1004061602ae9,0x10041803029d9,0x10040605022ed]
set_option maxHeartbeats 0 in
theorem cap_l_7_8 : LevelM cap_T cap_d_7_8 := capStep cap_l_6 (decHints cap_H 30 [0xf0eec4cadcf002af,0x41c4dcf38fec4cec,0x2af5b58fecfea0df,0xadf2b000b0dffcf6,0xab51f82]) (by decide +kernel)
def cap_d_7_9 : List EntM := decD cap_WS 512 7 [0x1801004060502131,0x1004061602931,0x1004180302931,0x20080cc83b0510d,0x80c2c050510d,0x83006050510d,0x20080c0a1202085,0x20080c0a5302085,0x20080c1c0502085,0x200af0060502085,0xd01004060502085,0x2301004060502085,0xd04004060502085,0x1104004060502085,0x100406a602085]
set_option maxHeartbeats 0 in
theorem cap_l_7_9 : LevelM cap_T cap_d_7_9 := capStep cap_l_6 (decHints cap_H 41 [0x61c63bfd06db2b2b,0xef7dffdb5f6fd3b0,0x2f44f0630dffdc5f,0x44f3af03b5df007,0xdcdc02fdf00cd5f0,0xfddb630df5]) (by decide +kernel)
def cap_d_7_10 : List EntM := decD cap_WS 512 7 [0x80100406a602085,0x100406051d885,0x80100406051d885,0x801004060702885,0x8010042e0302885,0x4008020303885,0x20080c0a1202095,0x20080c0a2202095,0x20080c0a5602095,0x20080c0e0502095,0x1004060502095,0x801004060502095,0x1e01004060502095,0x4004060502095,0x1004060702095]
set_option maxHeartbeats 0 in
theorem cap_l_7_10 : LevelM cap_T cap_d_7_10 := capStep cap_l_6 (decHints cap_H 39 [0xafdb68f4bdcdc4af,0xffdfdef7df4d5df4,0xbd5fc5f3af78f04a,0xababe5f1afbf3dfd,0xb03b5af495df54f0,0xab6afab3bf5fe5fa,0xf5f54fab]) (by decide +kernel)
def cap_d_7_11 : List EntM := decD cap_WS 512 7 [0x10040605021fd,0x8010040605021fd,0x4004060502195,0x1004060702195,0x801004060502279,0x200854180304829,0x200854180303029,0x2009ac0a1202029,0x2008380a1202029,0x801004061302029,0x20080d7a0502029,0x20080c7c0502029,0x200840380502029,0x20080ca80502029,0x180080c200502029]
set_option maxHeartbeats 0 in
theorem cap_l_7_11 : LevelM cap_T cap_d_7_11 := capStep cap_l_6 (decHints cap_H 46 [0x7c03f5df4b06f0ab,0xf726df1db5b16fdb,0xc7c7c3f5df9c726d,0x8f726df26f0216f9,0x2feb6df46f536f58,0x692f05256f64fdc8,0xaf05b0adfb89df00,7]) (by decide +kernel)
def cap_d_7_12 : List EntM := decD cap_WS 512 7 [0x2e0080c200502029,0x2078041c0502029,0xd010041c0502029,0xd040041c0502029,0x20080cee0502029,0x2009b0060502029,0x213004060502029,0x21e004060502029,0xa701004060502029,0x3601004060502029,0x8601004060502029,0x1804004060502029,0x20080c0e8702029,0x2008400e1c02029,0x1004061d02029]
set_option maxHeartbeats 0 in
theorem cap_l_7_12 : LevelM cap_T cap_d_7_12 := capStep cap_l_6 (decHints cap_H 34 [0xf5af62f56fa2f66f,0x3f98f6af44f25f8a,0xc5dc5aaf009af55c,0xe01efac046fbaf5d,0x274f0eec2b0adf59]) (by decide +kernel)
def cap_d_7_13 : List EntM := decD cap_WS 512 7 [0x1004062d02029,0x20080c0e5402029,0x215004060702029,0x1801004060702029,0x3601004060702029,0x200854061002029,0x2008bc060e02029,0x2008a0180302029,0x200854180302029,0x20080c0a3b5f029,0x20080c0a3b4f829,0x1004060550029,0x20080c0a121d829,0x100406751d829,0x100406641d829]
set_option maxHeartbeats 0 in
theorem cap_l_7_13 : LevelM cap_T cap_d_7_13 := capStep cap_l_6 (decHints cap_H 36 [0xf1afbafaaf064fec,0xfdaf53f505d0dfca,0xaf553f23f230df76,0xdfa8f0db06edfdc1,0xdb68f6db63bdc5c0,0x1edba8fdbccf]) (by decide +kernel)
def cap_d_7_14 : List EntM := decD cap_WS 512 7 [0x200830060509029,0x801004060709029,0x200830060544029,0x200830060511029,0x80100406070d829,0x801004060729829,0x20080c2c3e02829,0x801004065702829,0x801004061602829,0x18004061602829,0x20080c1c0702829,0x200830060702829,0xd04004060702829,0x200830060e02829,0x200831120302829]
set_option maxHeartbeats 0 in
theorem cap_l_7_14 : LevelM cap_T cap_d_7_14 := capStep cap_l_6 (decHints cap_H 34 [0xf1af36f1afbaf7af,0x2f1cef7dfbf3df66,0x1af1c64b0fd601c9,0x6b89df1af33f036f,0xf04f0b76fdaf0e5f,0x9e5df0bad0d]) (by decide +kernel)
def cap_d_7_15 : List EntM := decD cap_WS 512 7 [0x2008a0180302829,0x200854180302829,0x1004180302829,0x801004180302829,0x1e01004180302829,0x18004180302829,0x1004f00302829,0x80100406070e029,0x20080c0e1613829,0x801004060713829,0x100406070b029,0x80100406070b029,0x200830061003829,0x801004061003829,0x1004060e03829]
set_option maxHeartbeats 0 in
theorem cap_l_7_15 : LevelM cap_T cap_d_7_15 := capStep cap_l_6 (decHints cap_H 33 [0xbfd53f6eafb8f1af,0xf5d0dfdb688f64bd,0x3f78f092f1c84f92,0x84f76f92f0b0bdb5,0x27f43f8afa2f000b]) (by decide +kernel)
def cap_d_7_16 : List EntM := decD cap_WS 512 7 [0x801004060e03829,0x1004180303829,0x80103c020303829,0xd04008020303829,0x2304008020303829,0x1104008020303829,0x3904008020303829,0x6820020303829,0x8820020303829,0x200854180308029,0x1004500c01829,0x10042a0c01829,0x2008300605032fd,0x100c2604030cd,0x26000c0a04030cd]
set_option maxHeartbeats 0 in
theorem cap_l_7_16 : LevelM cap_T cap_d_7_16 := capStep cap_l_6 (decHints cap_H 59 [0xef0b37f98f0dbc5f,0xf74f00b53fac9e01,0x6f08af54f9af5ba2,0xab3af5e5df26f9c0,0xdb0ab05b98ff5f5b,0xdb5bdb16f5bdbd5f,0xdbfaf76fb5f53f60,0x32230b134df9d0df,0x8e3df8b2ec3b]) (by decide +kernel)
def cap_d_7_17 : List EntM := decD cap_WS 512 7 [0x21580c0a04030cd,0x180100c0a04030cd,0x100c2c05030cd,0x2008300605030cd,0x10300605030cd,0x10041c1302026,0xc0041c0502026,0x10041c0709026,0x1004184802826,0x1124180302826,0xc004180302826,0x17004180302826,0x100406071f026,0x10041c070e026,0x100418070e026]
set_option maxHeartbeats 0 in
theorem cap_l_7_17 : LevelM cap_T cap_d_7_17 := capStep cap_l_6 (decHints cap_H 38 [0x20df8b1c2008e3df,0xb0b3b0b3b1c1c8b4,0x5f56fcb0bcb9b8b3,0x36fc8f57f46fc8f3,0x66f7afeafb8f14f,0x1ef9cf84f0bf92f,158]) (by decide +kernel)
def cap_d_7_18 : List EntM := decD cap_WS 512 7 [0x400802030e826,0x4008020316826,0x400406072a026,0x103c020e03826,0x6808020e03826,0x6820020e03826,0x1098020303826,0x10f0020303826,0xc020020303826,0x1b020020303826,0x10042a0307026,0x10042a0c24026,0x10045e0c01826,0x1054920c01826,0x1005000c01826]
set_option maxHeartbeats 0 in
theorem cap_l_7_18 : LevelM cap_T cap_d_7_18 := capStep cap_l_6 (decHints cap_H 28 [0xdd0df64f74fdd0df,0xf98f97f8af87fa2f,0xf1afc8faaf9af0a9,0x230df5d0df00bfba,0xfdaffaf94f55f76f,0xad0df9d0df94]) (by decide +kernel)
def cap_d_7_19 : List EntM := decD cap_WS 512 7 [0x10042a0c01826,0x180042a0c01826,0x68042a0c01826,0x1098020303aa2,0x10042a0c01a2a,0x10041c130206a,0x400802030e86a,0x400802031686a,0x103c020e0386a,0x109802030386a,0x10f002030386a,0x10042a0c0186a,0x103c020e03852,0x1004066d03852,0x1098020303852]
set_option maxHeartbeats 0 in
theorem cap_l_7_19 : LevelM cap_T cap_d_7_19 := capStep cap_l_6 (decHints cap_H 21 [0xffcf0b0df088f53f,0x8f38fecfd8fa7f48,0xdfdcf2af065f58fd,0x2f75ffbea0]) (by decide +kernel)
def cap_d_7_20 : List EntM := decD cap_WS 512 7 [0x111c020303852,0x10042a0307052,0x10042a0c018a6,0x68042a0c018a6,0x10042a0c018ca,0x2300418030281a,0x103c02071f01a,0x109802070e01a,0x1004060e0e81a,0x103c020e0e81a,0x8020e0e81a,0x100418030e81a,0x109802030e81a,0x10f002030e81a,0x103c020e1681a]
set_option maxHeartbeats 0 in
theorem cap_l_7_20 : LevelM cap_T cap_d_7_20 := capStep cap_l_6 (decHints cap_H 19 [0xd8f0afec24f740df,0x91ffbe8fdd0df18f,0x1f91f28ff9fd67df,0xb7f91f91fec9]) (by decide +kernel)
def cap_d_7_21 : List EntM := decD cap_WS 512 7 [0x109802031681a,0x23004060e0381a,0x1004d40e0381a,0x1004840e0381a,0x4004840e0381a,0x103c400e0381a,0x112c020e0381a,0x1188020e0381a,0x10d4020e0381a,0x1154020e0381a,0x60020e0381a,0xd8020e0381a,0x2300418030381a,0x100582030381a,0x130802030381a]
set_option maxHeartbeats 0 in
theorem cap_l_7_21 : LevelM cap_T cap_d_7_21 := capStep cap_l_6 (decHints cap_H 31 [0xe9fbcfd9f91f08f8,0xc7f91f3f3df85ffb,0x7fd7fb9f91f3f3df,0xbff7f8b8fb2bc8fe,0xd4f6bc9f8bfb8b80,107]) (by decide +kernel)
def cap_d_7_22 : List EntM := decD cap_WS 512 7 [0x103c02150701a,0x680802150701a,0x682002150701a,0x1004920c2401a,0x1004fa0c0181a,0x180042a0c0181a,0x230042a0c0181a]
set_option maxHeartbeats 0 in
theorem cap_l_7_22 : LevelM cap_T cap_d_7_22 := capStep cap_l_6 (decHints cap_H 7 [0xf94fa5f34f95fe8f,0xe8f5e01e]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_7 : List EntM := ((((cap_d_7_0 ++ cap_d_7_1) ++ (cap_d_7_2 ++ (cap_d_7_3 ++ cap_d_7_4))) ++ ((cap_d_7_5 ++ (cap_d_7_6 ++ cap_d_7_7)) ++ (cap_d_7_8 ++ (cap_d_7_9 ++ cap_d_7_10)))) ++ (((cap_d_7_11 ++ (cap_d_7_12 ++ cap_d_7_13)) ++ (cap_d_7_14 ++ (cap_d_7_15 ++ cap_d_7_16))) ++ ((cap_d_7_17 ++ (cap_d_7_18 ++ cap_d_7_19)) ++ (cap_d_7_20 ++ (cap_d_7_21 ++ cap_d_7_22)))))
set_option maxRecDepth 16384 in
theorem cap_l_7 : LevelM cap_T cap_d_7 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_7_0 cap_l_7_1) (LevelM_append cap_l_7_2 (LevelM_append cap_l_7_3 cap_l_7_4))) (LevelM_append (LevelM_append cap_l_7_5 (LevelM_append cap_l_7_6 cap_l_7_7)) (LevelM_append cap_l_7_8 (LevelM_append cap_l_7_9 cap_l_7_10)))) (LevelM_append (LevelM_append (LevelM_append cap_l_7_11 (LevelM_append cap_l_7_12 cap_l_7_13)) (LevelM_append cap_l_7_14 (LevelM_append cap_l_7_15 cap_l_7_16))) (LevelM_append (LevelM_append cap_l_7_17 (LevelM_append cap_l_7_18 cap_l_7_19)) (LevelM_append cap_l_7_20 (LevelM_append cap_l_7_21 cap_l_7_22)))))
def cap_d_8_0 : List EntM := decD cap_WS 512 8 [0x200814080605979,0x201814080654a2d,0x20080c0a0403205,0x801004060503231,0x20083006050328d,0x20080c0a0404aa9,0x20080c0a04032a9,0x20080c080605945,0x10020080c080605945,0x40101814080605a91,0x101814080605929,0x40101814080605929,0x100101814080605929,0x40101814080605a09,0x20080c0a04031a5]
set_option maxHeartbeats 0 in
theorem cap_l_8_0 : LevelM cap_T cap_d_8_0 := capStep cap_l_7 (decHints cap_H 131 [0x2bab11efe0fe0f7b,0xef7b7becf95f7b7b,0xbc1f82bf1f9b3b11,0x8f8df538df12131c,0x538df538df7b8df2,0xfc2adf538df7b8df,0x1ef52fcf4dfbb11e,0x1efdbdb6dbb3fbb1,0x205dfcbcbdb5bcb1,0xdf6dbdb11efcb02f,0xeb11ef0bcefdfcef,0xb0bcefdfcefdf60b,0xb0beb11effb11ef0,0x50df1e9bdcfcb8b8,0x15fcb9b2b17fe0fc,0x3f07f03fea0df89b,0xef12f9b60f4882bd,0x5be0f9b9b49b7b11,0xdf7bcb4cb82f8bcb,0x3f7b7b11ef62fc50,0x7b11ef72f25f81f0,0xef4c3f7b07f9b7b4,0x39b33cb3e0f37b11,3]) (by decide +kernel)
def cap_d_8_1 : List EntM := decD cap_WS 512 8 [0x10020080c0a04031a5,0x401018140806048d1,0x20080c0a04048d1,0x401018140806190d1,0x20080c0a04190d1,0x2008142404030d1,0x4010181c0a04030d1,0x20080c0a04030d1,0x10020080c0a04030d1,0x3c020080c0a04030d1,0x20085c0a04030d1,0xd010040a04030d1,0x20080c0e04030d1,0x20080c0a040320d,0x5c020080c0a040320d]
set_option maxHeartbeats 0 in
theorem cap_l_8_1 : LevelM cap_T cap_d_8_1 := capStep cap_l_7 (decHints cap_H 79 [0xf1bf337b2b33f23f,0xbf0e32c35b33636d,0xdde0f1e3835b0e31,0xbcb61f87b3cbcb2c,0x1ef339b3cb3e0f39,0x3363f0d43f04f0c1,0xdcbb48df3e0f39b,0xb38363f5be0f3e38,0xbcb43fcb8b5be0fc,0x7b27f7b1c11ef5b5,123]) (by decide +kernel)
def cap_d_8_2 : List EntM := decD cap_WS 512 8 [0x401018380a040482d,0x20080c0a040482d,0x10020080c0a040482d,0x401018380a040a02d,0x20080c0a040a02d,0x10020080c0a040a02d,0x20081424040302d,0x40f008380a040302d,0x1a02008380a040302d,0x4602008380a040302d,0x1a08008380a040302d,0x4011200c0a040302d,0x4011000c0a040302d,0x4470080c0a040302d,0x40f0080c0a040302d]
set_option maxHeartbeats 0 in
theorem cap_l_8_2 : LevelM cap_T cap_d_8_2 := capStep cap_l_7 (decHints cap_H 109 [0xbacf0bf9f18fb7f,0xf0af0e0b5bf1f17f,0x5b89f65f0b3b0b08,0x28fd9f0b8cf0b75f,0xfc7fb9fa7f24f99f,0xb81f7bd3f0b0b85,0xf80b3b0bd7f79f0e,0x7b7b2be7f7b81fe9,0xfdde0f9b7b3b11ef,0x4fcbfcf82b9b2b65,0xf44fe5f848f7b9b3,0xf54f57f60f9b8b38,0x7b9d2b97f7b58f68,0xf06f2af78ff5f45f,0xb16f0bd58df2bfa5,0xb3c9df0b67fccf0,0x6df56f0b60f0b26f,0x73f9b8b0bb4]) (by decide +kernel)
def cap_d_8_3 : List EntM := decD cap_WS 512 8 [0x1a020080c0a040302d,0x46020080c0a040302d,0x22020080c0a040302d,0x72020080c0a040302d,0x1a080080c0a040302d,0x22080080c0a040302d,0xd0080c0a040302d,0x2078040a040302d,0x1002078040a040302d,0xd010040a040302d,0x23010040a040302d,0xd040040a040302d,0x2008bc06040302d,0x1002008bc06040302d,0x20080c0e050302d]
set_option maxHeartbeats 0 in
theorem cap_l_8_3 : LevelM cap_T cap_d_8_3 := capStep cap_l_7 (decHints cap_H 163 [0x8f0ba9f446f0b14f,0xf7b73f0b5c0df0ba,0x3fb46df36f0bd58d,0xbc5fb8f81f9cf7b7,0xc9df7b73f3afeaf0,0xf47f5b9b7b9b40b3,0xb7af8bcb5b5bcf9d,0x8bcbb3adf8b11efc,0x3f9b15f3b11ef73f,0xfe0fbcf950df89ff,0x2b60f60f66fb5f60,0xfe9f7b2bfc9ff7f8,0x6b11ef7b7b67f892,0xf75f7b37f7b11ef8,0xb84f8fbe0f7bcf9d,0xb11ef7b73f80e7bf,0x55f7b87f7b11ef86,0x7b73f82be0f7b24f,0xfb7b35f7b11ef8fb,0xf8fb7bcf9df7b99f,0xb7b7b73f7b7bfb74,0xbcb9bcbf9fe0f1e9,0x58f9b38f9bcb64f8,0xe8b9d2afa2f9d85f,0x80afe0f21f0b8b80,0x1f8b21f8b8bfcf8b,0x88bb5f0b0df48b2]) (by decide +kernel)
def cap_d_8_4 : List EntM := decD cap_WS 512 8 [0x10020080c0e050302d,0x10020085c1c050302d,0x20083006050302d,0x10020083006050302d,0x20085c06050302d,0x10020085c06050302d,0x8010042e050302d,0x20080c1c070302d,0x10020080c1c070302d,0x100406070302d,0x80100406070302d,0x20080c0a0404a11,0x20080c0a0403211,0x20080c0a040330d,0x20080c0a0403311]
set_option maxHeartbeats 0 in
theorem cap_l_8_4 : LevelM cap_T cap_d_8_4 := capStep cap_l_7 (decHints cap_H 167 [0xbc9d88b21f8b879f,0xb9b18fe0f9b49b9b,0x8f9b44f2b464fcb8,0x2b78f2ba2fc7fcb6,0xaf4df49bab11ef9b,0x1efb46df4b46df3b,0xc5f3bcbb3adf48b1,0xf2b28f472ffb2b9b,0x3af2b2bb46dfaf4d,0xdf77f0b0e8bb46df,0x64f8b21f8bb7f6f4,0xfbcbc8b8b26f8b8b,0xfbca2fb9f54f8be5,0x8b8be3f05f8b0bf5,0xb82f62f8b12fc1f,0xb6f4df77f0b21f0b,0x5f8b77f0b77f08f0,0x21fcaf21f4af21fd,0x7af46f8b66f56f8b,0xf813f5c0df06f84f,0xe7f0bd9fe0fc3f25,0x1f6af5affb77fd7f,0xa8f8b74f8b8f92f2,0xef0b3b36f16feaf8,0xb3b3b8af0b0b2c11,0xb0b2c11ef0be0f7,0xb3c11ef59b7b3b9b,832311]) (by decide +kernel)
def cap_d_8_5 : List EntM := decD cap_WS 512 8 [0x20080c0a0403295,0x20080c0a0403315,0x20080c0a0403215,0x10020080c0a0403215,0x20780c0a04048b1,0x110100c0a04048b1,0x20080c2604030b1,0x30020080c0a04030b1,0x20080c2c05030b1,0x2008300605030b1,0x8010040607030b1,0x1a020080c0a04052ad,0x20080c0a0405319,0x20080c0a042198d,0x4010181424040518d]
set_option maxHeartbeats 0 in
theorem cap_l_8_5 : LevelM cap_T cap_d_8_5 := capStep cap_l_7 (decHints cap_H 105 [0xf3db11ef3298f2e1,0x48df5b5b3164c11e,0x98f3119af0c35b3b,0x5b20e133147df321,0x2364c11ef35b3a33,0x9b45c11ef60edb46,0xedb9af0edb6cb0d,0xdc307df32cdb8b5b,0x3eb2566031df0b60,0x3b3b10f8f3b3b0b,0xeddf33baaf23bbaf,0x213b13b003fdf0c,0xe46df307df02]) (by decide +kernel)
def cap_d_8_6 : List EntM := decD cap_WS 512 8 [0x20080c26040d065,0x20080c260403065,0x20080c0a1202065,0x20080c0a1302065,0x1004061302065,0x20080c0a1b02065,0x20780c3e0502065,0x20080c200502065,0x215004060502065,0x100207804060502065,0xd01004060502065,0x207804060702065,0x20080c2005021f9,0x21a80406050231d,0x20080c2005021d9]
set_option maxHeartbeats 0 in
theorem cap_l_8_6 : LevelM cap_T cap_d_8_6 := capStep cap_l_7 (decHints cap_H 224 [0xb1ba3bdc2cec3b3b,0x2f3b3baec3b41b31,0xdf31b1ba3b22f2c2,0xc6c0dd02ec3b4636,0x22c6c11ef88f4316,0x12c4c2c70f03b2c0,0xc431ba2cdd0df431,0x431ba3b3b2c3bec4,0x31baec0bf76f2c3b,0xa3daf431ba2cfaf4,0x3cd8f41c040434a4,0xdddf4ce76df131a4,0x4abdddfa147dfab,0x13c424e8f40b00b4,0x1142453f094f4043,0x9d0dffaf03bfdc33,0xb04baabaad0df5b1,0xdf25c2a1a2ca0aba,0x5c05c00bedf5c03f,0xf4c2c8f5b4c4c3bf,0xb6065b94f7c11e,0x313c63c64e0df60b,0xaedfa003fdf4c0e1,0x8c11ef8c11efa4ce,0xb00b8fadf05a411,0x3156567e0df6]) (by decide +kernel)
def cap_d_8_7 : List EntM := decD cap_WS 512 8 [0xd010040605021d9,0x20080c0a1202131,0x20080c0a1b02131,0x20080c200502131,0xd01004060502131,0x20080c0a0405321,0x4010181424040510d,0x10181436040510d,0x1018400a040510d,0x20080cea040510d,0x20080c0a3b0510d,0x1004060502085,0x801004060502085,0x20080c0a0405095,0x20080c0a0404895]
set_option maxHeartbeats 0 in
theorem cap_l_8_7 : LevelM cap_T cap_d_8_7 := capStep cap_l_7 (decHints cap_H 213 [0xb3152c30abab0535,0xe0df6312b2b0dd02,0xf62b0062b6c11ef9,0xb00b0631362bae0d,0xab313c626be0df60,0x32b30abab08e0df3,0xb610eeb10525c031,0x31df103fdf262e13,0x1c6060662111df61,0x6162de0df61c63b0,0xf60b0b63b00b0606,0xbfa30df66166ee0d,0xdf2263bdc653b64,0xc663b64bfdb2e6a3,0xe60ce0df063bd,0xf0df630dfdc9f0df,0xf9e0dcdc2f0dfdc7,0xffddc0c630dffe0d,0xd3f0dffddc0c630d,0xf008f0dfaf0dfdcf,0xf0cf0dfdf0dfbf0d,0xf630df0f0df9c11e,0xdf4f0df1f0df5f0d,0xb3052cab0dc0c6f0,0xdc33babdc0eab03e,0x3abdc0eab30eab3b,0xabab3bab]) (by decide +kernel)
def cap_d_8_8 : List EntM := decD cap_WS 512 8 [0x20080c0a0403095,0x1004060502095,0xd01004060502095,0x20080c0a0405195,0x20080c0a0404995,0x1004060502195,0x20080c260404829,0x401018c40a0404829,0x30020080c0a0404829,0x20080c2c0504829,0x200830060504829,0x20080c260403029,0x401018c40a0403029,0x30020080c0a0403029,0x20080c2c0503029]
set_option maxHeartbeats 0 in
theorem cap_l_8_8 : LevelM cap_T cap_d_8_8 := capStep cap_l_7 (decHints cap_H 200 [0xab3ab3abdc0eab33,0xc33b3bdc3b0eab3b,0x5bf101dfab3b3b3d,0x6bf301dfab3ab3ab,0x1df3b37bf3ef0df,0x3ab5b5b33b33b334,0xd5dd27c00e3001df,0xc1217ceb01eb34bd,0x7c11dd317c21611d,0xe4b117c24b13121,0xdf22c4b63134bdd2,0x901df4b63137ca01,0x223113631263132c,0xc330ec3b632ac2ec,0x1cdb2c1c4bdc0ddd,0xd31df3b1c63b1cfd,0xb3b0bfd0b0b4b1c,0x1df841df3b0b6fd,0x3b22c23bac11ef3c,0xdc1bfeb0ec2631b3,0x2c4bac11ef6eb0dd,0x4b661c4b1c4b1c4b,28]) (by decide +kernel)
def cap_d_8_9 : List EntM := decD cap_WS 512 8 [0x200830060503029,0x401018400a1202029,0x4012680c0a1202029,0x4010b80c0a1202029,0x60020080c0a1202029,0x10020080c0a1202029,0x1a020080c0a1202029,0x20080c0e1202029,0x4012680c0a8d02029,0x4010b80c0a8e02029,0x401018400a2202029,0x1a020080c0a2202029,0x1004061302029,0x10020080c0a1b02029,0x300080c0a1b02029]
set_option maxHeartbeats 0 in
theorem cap_l_8_9 : LevelM cap_T cap_d_8_9 := capStep cap_l_7 (decHints cap_H 105 [0xb0b4b0b4bbc11ef6,0xd01df4b660b4b0b4,0x8dfdd2511df268bf,0xfdddc2c3bb46dfb4,0x31df9bffe0dfe01d,0xdff01df09f2cabf5,0x1fcc11ef0dd02ef0,0xbfac22531df6c6c6,0xdf1731dfb48df32b,0x9f2611df297dfb11,0x2c2ec2c19f317bf1,0x21dfac2c261b33b2,0x32c011df631b3ec5,0xffd31b3633ac631b,0xdf3b1c620831dfcb,0x13b2d31]) (by decide +kernel)
def cap_d_8_10 : List EntM := decD cap_WS 512 8 [0x20080c0e1b02029,0x10020080c0a5302029,0x1a020080c0a5602029,0x20080d580502029,0x20080d1e0502029,0x20080d5a0502029,0x20080d200502029,0x1a020080cf20502029,0x20080c380502029,0x20080cae0502029,0x20080c4e0502029,0x20080c2c0502029,0x401018400e0502029,0x1a020080c0e0502029,0x20780c3e0502029]
set_option maxHeartbeats 0 in
theorem cap_l_8_10 : LevelM cap_T cap_d_8_10 := capStep cap_l_7 (decHints cap_H 181 [0x1df1cdbfac1c0202,0xcbf0f0df225bac83,0x2202dd001df931df,0xf6312dc11ef026c0,0x26c00e2ddfd2e11d,0x6dc63eb0220dddd,0xc02263136061c026,0x83fdc063eb33b021,0x9b11ef6c02202dd5,0xdf6312dc11ef0202,0xef06cdd311df2f11,0x6c02c9bf6c6ccc11,0x260609f63102ac0,0x606069c11efac61c,0xdb1c2c1c00e1c313,0x2ccbf661c3b1cdbf,0x1f06313211df01c0,0x311df565acf31df6,0xf5ac0ebf61f101df,0xdf3bdddf2115411d,0x3bdddf3147]) (by decide +kernel)
def cap_d_8_11 : List EntM := decD cap_WS 512 8 [0x110100c3e0502029,0x20080cdc0502029,0x4010600c200502029,0x4011400c200502029,0x10020080c200502029,0x3c020080c200502029,0x300080c200502029,0x20080cd60502029,0x20080c1c0502029,0x10020080c1c0502029,0x20080c880502029,0x20080c620502029,0x200b24060502029,0x200ab8060502029,0x200a44060502029]
set_option maxHeartbeats 0 in
theorem cap_l_8_11 : LevelM cap_T cap_d_8_11 := capStep cap_l_7 (decHints cap_H 173 [0x2302202dd35b2311,0xdf6336313dc11ef5,0x41dffbfc21df6f41,0xdf8d29f051dffd63,0xdf3b0b0b64b05741,0xb00b0b0613b3b841,0xb3b0631e01df52c0,0x151dfe31df0e0b00,0x1ef541df141df0b0,0xdf2b21df52c0bec1,0xf711df000b631f01,0xf1f0df8cfacf811d,0xf911df08d29f251d,0x2528d8d02202dda7,0xef2ac63126c11ef2,0x52c305bdc04bfc11,0xbceddf3ab316312c,0x52cab30ab30f8f3a,0x60b00b6063003313,0x52c0b00b4b631065,0x63eb00b]) (by decide +kernel)
def cap_d_8_12 : List EntM := decD cap_WS 512 8 [0x200938060502029,0x200830060502029,0x200960060502029,0x2009e8060502029,0x200964060502029,0x23d804060502029,0x215004060502029,0x21a804060502029,0x100207804060502029,0xca01004060502029,0x1a0801004060502029,0x460801004060502029,0x220801004060502029,0x720801004060502029,0x1801004060502029]
set_option maxHeartbeats 0 in
theorem cap_l_8_12 : LevelM cap_T cap_d_8_12 := capStep cap_l_7 (decHints cap_H 193 [0xef541df60b00b606,0xe0b310626560d11,0xb351dff31df0e0b0,0x1df52c29f660b3b0,0xdf2011063100b2d2,0x1b31b6c11ef3003f,0x26063611297df125,0x1362656941df68d0,0x1ef30fdadf5b03b3,0xd02606363152c1d1,0x721df60633136568,0x113311656d11df0,0x152eaedf3003fdf2,0x1dfdc31b11fc11ef,0x5b1711df011df045,0xf8f3babab3c11df,0xdf313052cab0abab,0x1ef551df301df3f0,0x30811df9c11ef9c1,0xc651df801df4f0df,0x104a6df751df4bd,0x1ef851dfb01dfdc3,0xf0abfbbf0dcdd2d1,0x1df52c3d11efac09,0x313251]) (by decide +kernel)
def cap_d_8_13 : List EntM := decD cap_WS 512 8 [0x2e01004060502029,0x1a1e01004060502029,0x3f01004060502029,0x9201004060502029,0x2301004060502029,0xd04004060502029,0x1104004060502029,0x1004067502029,0x20080c0e1c02029,0x20080c0e2702029,0x20080c200702029,0x207804060702029,0xd01004060702029,0x1101004060702029,0x2008a0061002029]
set_option maxHeartbeats 0 in
theorem cap_l_8_13 : LevelM cap_T cap_d_8_13 := capStep cap_l_7 (decHints cap_H 235 [0x1df51b20c00c2011,0x401df0e13a11df61,0xb204b315acfc11ef,0x3abab0e10e352305,0x5dddd2c30ababf8f,0x2cab0701df3ab3eb,0xbf5bab5f0dfab315,0xfab3b951dfebfab6,0xab05b911df4d11e,0x1df5b7c6f0df7cdb,0xcdb5ba51dfdb7c90,0x10fd8df0c15b5b7,0x552aaf25220ffdf2,0x528d6623b8d25226,0xdd02663b66252652,0xf9b11ef6c6c06c02,0xef921df0cf22a41d,0xc0202321df229b11,0xc41df1cdbfb41df1,0xf0b00b00b225b0cf,0x51df0b351dff41d,0x5b2321df2fbf50cf,0xbedf5c03fdf0e2,0xdf5b22451df5c05c,0xbab5b721df225421,0xdf551dfabab05bf5,0x25621dfab0ab0951,0xf7c7ca01df5b225b,0xb2527c0a51df751d,0xdf6c21df662625b5,0x66fbfc51]) (by decide +kernel)
def cap_d_8_14 : List EntM := decD cap_WS 512 8 [0x1004500302029,0x100406051d829,0x1004061602829,0x801004060702829,0x200830061002829,0x1004180302829,0x8010042e0302829,0x4008020303829,0xd0100406050232d,0x200830060503331,0x2018142404030cd,0x2018143604030cd,0x401018400a04030cd,0x2018400a04030cd,0x1a020080c0a04030cd]
set_option maxHeartbeats 0 in
theorem cap_l_8_14 : LevelM cap_T cap_d_8_14 := capStep cap_l_7 (decHints cap_H 287 [0x523b230df26552e2,0x6523b662528d6622,0xbaf1e09f0df0665,0x31dfdbe21df004b0,0x1df006db3bf21df3,0x3b66dbdb66db3b13,0x4b1c3b1cfd1c2c66,0xcdbfdb2c1cde0df6,0x3ba31dfdb662c3b2,0x663b66dbcbf66db,0xedb531dfbf0df1e,0x1dfcc11efdb831df,0xc11efdb3bdb61f93,0xe31dfebfaccbfdb9,0x1df6341df660b6db,0xb3b0bfd66b51dfc5,0xf0bee0df64b0bfd0,0xdf441df631df3b8b,0xf741df66731dfd51,0x41df3b660d3b141d,0xbcf0df006629f662,0xdbec11ef3bb48df3,0x541df29f3b0d11ef,0xa41df0df0df6e05b,0xe41dfdbc41df0edb,0x51df451dfdbdbdbf,0x251df951df551df0,0x51dfdb651df151df,0xbab851dfdba51df7,0x1383f30ababf8f3a,0x51df676df4b0b0b3,0xb105df1e4b676dfe,0xd0e200e2120cb4b0,0x261df9b26c06c22d,0x129bbc6df2dc11ef,0x1df8b1c03c2e2022,0xdf0b1bf228b9b236,0xf10b3b161df12461,0xf29b208b0b3b061d,0x9b0b00b0b1bf9be0,0xab19b29b29b561df,15120]) (by decide +kernel)
def cap_d_8_15 : List EntM := decD cap_WS 512 8 [0x20780c0a04030cd,0xcd0100c0a04030cd,0xd0100c0a04030cd,0x110100c0a04030cd,0x20080c0a04032bd,0x22020080c0a04032bd,0x20080c260403101,0x42b0080c0a0403101,0x30020080c0a0403101,0x20080c2c0503101,0x200830060503101,0x200854180303026,0x2009ac0a1202026,0x2008380a1202026,0x801004061302026]
set_option maxHeartbeats 0 in
theorem cap_l_8_15 : LevelM cap_T cap_d_8_15 := capStep cap_l_7 (decHints cap_H 166 [0x4efdf35d11ef221,0xb225c05c05c21101,0x11ef10e3b2f51df3,0xc07c21010110e26d,0xdfab3b133b9b0e27,0xabab20ab0ab3820,0xc210101322128bab,0x7c00113b9b227c07,0xf7c4c111bf3e0f4c,0xdf28b2a11bf1025d,0xfa7d11ef8b22ff51,0x8bd5adfec43bb1ad,0x61df01bf2161df8b,0xb8b4b450b1adf4b2,0x7d11ef0e4b361dfd,0xef4b44b1c41c1bf4,0x561df461df0b5c11,0xadf40b4b1bf40e4b,0x636df1b1df3bcbb5,0xe01dfc07df5d01df,0xdf761df5861df8af,0x71df265ff01dfe87,0x11df2661df1]) (by decide +kernel)
def cap_d_8_16 : List EntM := decD cap_WS 512 8 [0x20080c7c0502026,0x200840380502026,0x20080ca80502026,0x180080c200502026,0x2e0080c200502026,0x2078041c0502026,0xd010041c0502026,0x23010041c0502026,0xd040041c0502026,0x20080cee0502026,0xd01004880502026,0x2009b0060502026,0x213004060502026,0x21e004060502026,0xa701004060502026]
set_option maxHeartbeats 0 in
theorem cap_l_8_16 : LevelM cap_T cap_d_8_16 := capStep cap_l_7 (decHints cap_H 50 [0xb5adf211df00686f,0xf0311df63f5bdadf,0xdfbc6dfb61df411d,0x1df611dfc61df511,0xf89f711df661df37,0xf24f75f811df471d,0xa11df599f911df1c,0xb11df5fc11ef227f,0xc11df00671df052f,0x3b9df4a6df771df0,0x11df514bdf0d11df,14]) (by decide +kernel)
def cap_d_8_17 : List EntM := decD cap_WS 512 8 [0x3601004060502026,0x8601004060502026,0x1804004060502026,0x20080c0e8702026,0x2008400e1c02026,0x1004061d02026,0x1004062d02026,0x20080c0e5402026,0xd01004200702026,0x215004060702026,0x1801004060702026,0x3601004060702026,0x200854061002026,0x2008bc060e02026,0x2008a0180302026]
set_option maxHeartbeats 0 in
theorem cap_l_8_17 : LevelM cap_T cap_d_8_17 := capStep cap_l_7 (decHints cap_H 54 [0xf09f50f11df563f0,0xfacabf0761df871d,0xbdadf63f5f61df0c,0xf2071df0eec321df,0xc171dfec421df22b,0x21df271df0521dfe,0xdf721df771df63f6,0x3f039f0bbf61f871,0x1dffbfa4f921df56,0x21df230dfa71dfc7,0xc21df5a4ff9fb]) (by decide +kernel)
def cap_d_8_18 : List EntM := decD cap_WS 512 8 [0x200854180302026,0x200830060509026,0x801004060709026,0x200830060544026,0x200830060511026,0x80100406070d826,0x801004060729826,0x20080c2c3e02826,0x801004065702826,0x801004061602826,0x18004061602826,0x20080c1c0702826,0x200830060702826,0xd04004060702826,0x200830060e02826]
set_option maxHeartbeats 0 in
theorem cap_l_8_18 : LevelM cap_T cap_d_8_18 := capStep cap_l_7 (decHints cap_H 46 [0xfbc6dfb61dfd21df,0xf861df61f871df8b,0x61df631df61f531d,0x1f831df731df19fc,0x1df1c86f1c931df6,0xccbfdb01c9bf60a3,0x861df61fd31df1c1,0x5adf61f0afe31df0,0xc71dfebf0f31df6b,0x18f141df0ba71df]) (by decide +kernel)
def cap_d_8_19 : List EntM := decD cap_WS 512 8 [0x8010042e0e02826,0x200831120302826,0x2008a0180302826,0x200854180302826,0x1004180302826,0x801004180302826,0x1e01004180302826,0x18004180302826,0x6804180302826,0x1004f00302826,0x80100406070e026,0x20080c0e1613826,0x801004060713826,0x4004060713826,0x100406070b026]
set_option maxHeartbeats 0 in
theorem cap_l_8_19 : LevelM cap_T cap_d_8_19 := capStep cap_l_7 (decHints cap_H 53 [0xf9b6df0be71df28f,0xf61f341df02f241d,0xb441dfa61df961d,0xdb0b541df0b3ba4f,0x1df741df427df29f,0xf3b3b841df0b3b08,0x1df3b3b6db3b181d,0x1dfbc6df86f39f94,0xdfbd4df1ca41dfe6,0xdb5b1c1cc41dfb41,0xdbf1cdb086f1c]) (by decide +kernel)
def cap_d_8_20 : List EntM := decD cap_WS 512 8 [0x80100406070b026,0xf00802030b026,0x200830061003826,0x801004061003826,0x1004060e03826,0x801004060e03826,0x1004180303826,0x80103c020303826,0xd04008020303826,0x2304008020303826,0x1104008020303826,0x3904008020303826,0x6820020303826,0x8820020303826,0x200854180308026]
set_option maxHeartbeats 0 in
theorem cap_l_8_20 : LevelM cap_T cap_d_8_20 := capStep cap_l_7 (decHints cap_H 80 [0x427dfe41dfdb1c1c,0x27dfbd4dfdbbd4df,0xdf63fdbf41dfa4f4,0xfa71df86f0b0b051,0xf5b371df000be61d,0x8fb7f151df0b471d,0x9f251df1cf0db0b0,0xb0ba4facf61df0bd,0xdf071df351df0b05,0x451df671df5b371,0xf0551df0471df63f,0xdb751dfd58df651d,0xdf0eab851df5b6df,0xab0ab05b1cf5b271,0xdb0db5b0edb951df,0xb51dfa51df]) (by decide +kernel)
def cap_d_8_21 : List EntM := decD cap_WS 512 8 [0x1004500c01826,0x10042a0c01826,0x180100406050213e,0x100406160293e,0x100418030293e,0x10041803029f2,0x1004061602b3a,0x2130040605022a2,0x1004180302a2a,0x20080c5a130206a,0x80100406130206a,0x520100406130206a,0x2078041c050206a,0x21300406050206a,0x21e00406050206a]
set_option maxHeartbeats 0 in
theorem cap_l_8_21 : LevelM cap_T cap_d_8_21 := capStep cap_l_7 (decHints cap_H 73 [0xdfc51df3ba4f3b3b,0x1dfb71dfa71df081,0xdfc01dfd71dfdb18,0x2b676df69e0dfd51,0x2b676df6ae0df1c6,0xf8f6df6be0df0b3b,0x7e0df0b3b51f8fad,0x6e0df1c62b676df6,0xb665e0df00281df,0x1f4e0df0b3b381df,0x4c2cf681df3b76f6,0x781dfdafbd4dffaf,0x81df0bcf9d0df2cf,0xdf981df0ad0df008,0x53f3b9df4a6]) (by decide +kernel)
def cap_d_8_22 : List EntM := decD cap_WS 512 8 [0x180100406050206a,0x520100406050206a,0x1004061d0206a,0x1004062d0206a,0x21500406070206a,0x100406160286a,0x100418030286a,0x80103c02030386a,0x1004180302b3e,0x1004061302052,0x2078041c0502052,0x20080c620502052,0x20080cda0502052,0x213004060502052,0x215804060502052]
set_option maxHeartbeats 0 in
theorem cap_l_8_22 : LevelM cap_T cap_d_8_22 := capStep cap_l_7 (decHints cap_H 59 [0xc2dd0dfabd4df88f,0xc2bf4c581df0eec4,0xfec681df0eecc8f4,0x1c1c6694f981df0b,0x4a81df0b66d8f1c4,0xb781df581dfe8f0b,0xb676df63bf881df5,0x1df2b25d0df0b3b2,0xdf04fb48dfe9f8b8,0x49f023fb48dfc81,14]) (by decide +kernel)
def cap_d_8_23 : List EntM := decD cap_WS 512 8 [0x223804060502052,0x2008bc060e02052,0x1004061602852,0x20080c1c0702852,0x200830060e02852,0x1004180302852,0x11040042e0302852,0x4004060713852,0x100406070b052,0x801004061003852,0x1004060e03852,0x801004060e03852,0x80103c020303852,0x1c808020303852,0x6820020303852]
set_option maxHeartbeats 0 in
theorem cap_l_8_23 : LevelM cap_T cap_d_8_23 := capStep cap_l_7 (decHints cap_H 70 [0xdff81df9d0e81df0,0x1f4b2b1c1c85f740,0xf0bf81df9d79f086,0xf1c4a6df3b2b0bc7,0x802bfb1c2b2bdb81,0xf81dffb0e0b63f2b,0xb81df000be81dffb,0x7f802bd7fb9f881f,0xbdb49f8b81dffb0e,0x8881ffb8abc81df2,128]) (by decide +kernel)
def cap_d_8_24 : List EntM := decD cap_WS 512 8 [0x8820020303852,0x10040613020a6,0x100406b0020a6,0x10040616028a6,0x10041803028a6,0x68041803028a6,0x68200203038a6,0x10040616028ca,0x10041803028ca,0x88200203038ca,0x20780438130201a,0x2078041c130201a,0x10041c130201a,0x20788006130201a,0x108006130201a]
set_option maxHeartbeats 0 in
theorem cap_l_8_24 : LevelM cap_T cap_d_8_24 := capStep cap_l_7 (decHints cap_H 65 [0xf5b34ec3088db8db,0xf0b0b41c81c453ad,0xb8ab191df3b4091d,0xb661c86080885bf,0xf088db8db3b291df,0x1dff7f91fc91df2c,0x8b888b91f2b82b66,0x22b2fb4cc9f]) (by decide +kernel)
def cap_d_8_25 : List EntM := decD cap_WS 512 8 [0x521500406130201a,0x21300406130201a,0x24980406130201a,0x2078047c050201a,0x21580438050201a,0x460080c20050201a,0x2078801c050201a,0x2258041c050201a,0x21a8041c050201a,0x22a8041c050201a,0xc0041c050201a,0x2e0093806050201a,0x200ac406050201a,0x200b4006050201a,0x21588006050201a]
set_option maxHeartbeats 0 in
theorem cap_l_8_25 : LevelM cap_T cap_d_8_25 := capStep cap_l_7 (decHints cap_H 38 [0x828ad91df3bbd4df,0x7f82a1df391df3cf,0xc4dffd01ef3a1df6,0x1dfa5f5a1df34f83,0xf82b761dfddccf6a,0xf9b7b89bcb9b7a1d,0xfd8df5d4f52b48]) (by decide +kernel)
def cap_d_8_26 : List EntM := decD cap_WS 512 8 [0x22388006050201a,0x21599806050201a,0x26880406050201a,0x181500406050201a,0x2e1500406050201a,0x521500406050201a,0x26900406050201a,0x180114006050201a,0x2078043a1c0201a,0x2078045a1c0201a,0x2158040e1c0201a,0x20080c201d0201a,0x215004061d0201a,0x20080c202d0201a,0x215004062d0201a]
set_option maxHeartbeats 0 in
theorem cap_l_8_26 : LevelM cap_T cap_d_8_26 := capStep cap_l_7 (decHints cap_H 17 [0x6b61f0fd8dfdb8df,0xbedf0bedfbd4df6b,0xf0bedf291f991df0,0xe2b2bfb91d]) (by decide +kernel)
def cap_d_8_27 : List EntM := decD cap_WS 512 8 [0x100406d30201a,0x2e0080c20070201a,0x460080c20070201a,0x2009b006070201a,0x200ac406070201a,0x2078045e0e0201a,0xd010045e0e0201a,0xd040045e0e0201a,0x1e01004d8030201a,0x1005a8030201a,0x2238045e030201a,0x2158042a030201a,0x10041c070901a,0x1e0100418031101a,0x100418030981a]
set_option maxHeartbeats 0 in
theorem cap_l_8_27 : LevelM cap_T cap_d_8_27 := capStep cap_l_7 (decHints cap_H 48 [0xf2b2bf85b5b75b5b,0x5c2fdf5c2fdf9a1d,0xf8bd37dfca1dff2f,0xfea1df58fda1df38,0xc62bc2fdf62b3f2a,0x8b861df6f4df3c93,0xfb2b7a1df883a1df,0xe2b6b5adffcf8b8,4]) (by decide +kernel)
def cap_d_8_28 : List EntM := decD cap_WS 512 8 [0x2078042c3e0281a,0x20080c1c380281a,0x20083006380281a,0x100406d50281a,0x3780406160281a,0x1800406160281a,0x114006160281a,0x2078041c070281a,0xd0083006070281a,0x21300406070281a,0x207804180e0281a,0xd01004180e0281a,0xd04004180e0281a,0xd040042e0e0281a,0x11040042e0e0281a]
set_option maxHeartbeats 0 in
theorem cap_l_8_28 : LevelM cap_T cap_d_8_28 := capStep cap_l_7 (decHints cap_H 40 [0x9b46df19ffb0b3cf,0x6391df19f0b0b0df,0x61c81c1c81cfb4fb,0xf6b461fb5ffb861c,0xda1df44fcb2bca1d,0xb3adf78fea1df68f,0x3afc5f]) (by decide +kernel)
def cap_d_8_29 : List EntM := decD cap_WS 512 8 [0x100418480281a,0x1005ac030281a,0x20092418030281a,0xd0085418030281a,0x20088018030281a,0x20099818030281a,0x180100418030281a,0x2e0100418030281a,0x3780418030281a,0x1800418030281a,0xd0400418030281a,0x110400418030281a,0xc00418030281a,0x1700418030281a,0xd0f00418030281a]
set_option maxHeartbeats 0 in
theorem cap_l_8_29 : LevelM cap_T cap_d_8_29 := capStep cap_l_7 (decHints cap_H 48 [0x69b2b2b9b961dfdd,0xba61df8d11efcbcb,0xb61fe4f391df19fc,0xbb58df2b3c9df0b0,0x41b1df0b0b4cb0b0,0x3c9dfdb0b840df3b,0xb4b61dfb5adfdd0b,0xdf42bc61df49b2b2,635943]) (by decide +kernel)
def cap_d_8_30 : List EntM := decD cap_WS 512 8 [0x110f00418030281a,0x1f80418030281a,0x680418030281a,0x114018030281a,0x11040802e030281a,0x6804f0030281a,0x100418036b81a,0x100406071f01a,0x10041c070e01a,0x100418070e01a,0x80103c02070e01a,0x20080c1c071c01a,0x20083006071c01a,0x80103c02030e81a,0x400802030e81a]
set_option maxHeartbeats 0 in
theorem cap_l_8_30 : LevelM cap_T cap_d_8_30 := capStep cap_l_7 (decHints cap_H 70 [0x5b5b2bb58df7b9df,0x9df9bcb6cb43b4cb,0x5adf0b840df43b3c,0x8b86f6f4df0cb2bb,0x61df6f4df3cf6b6b,0x8a1df88b4a1df8be,0x1dfddd5f8b8bfb8b,0xcfb5adfb5adfcbf6,0xe91dff91df591df3,0xdf9a1df4af919ffb,0x791df581df19fb5a,0xefb071dfa91df5b,0xbf891dffb691df5b,0xfb5b2]) (by decide +kernel)
def cap_d_8_31 : List EntM := decD cap_WS 512 8 [0x80103c02031681a,0x400802031681a,0x20080c1c071381a,0x80080c1c071381a,0x80090806071381a,0x83380406071381a,0x80780406071381a,0x20080c1c070b01a,0x20090806070b01a,0x23380406070b01a,0x20780406070b01a,0x400406072a01a,0x400406074a01a,0x80103c061f0381a,0xd0400406100381a]
set_option maxHeartbeats 0 in
theorem cap_l_8_31 : LevelM cap_T cap_d_8_31 := capStep cap_l_7 (decHints cap_H 63 [0x1df8c91df5d681df,0xe88b872b8171dfd9,0xa1df9caf90a1df90,0xcd58df1c63f5af91,0x6af0e98b3b9df5b1,0xdfdb1cbd4df5b9fb,0xf1c3b9dfd58dfbd4,0xb5bfb271dffbfb3c,0xbdbdbcf4dffb5b95,0xf8bbdddfdbdb9db5,754701]) (by decide +kernel)
def cap_d_8_32 : List EntM := decD cap_WS 512 8 [0x110400406100381a,0x200890060e0381a,0x200880060e0381a,0x223804060e0381a,0x207804060e0381a,0xd01004060e0381a,0x2301004060e0381a,0x1101004060e0381a,0x3901004060e0381a,0xd04004060e0381a,0x1104004060e0381a,0x6804060e0381a,0x103c020e0381a,0x80103c020e0381a,0x6808020e0381a]
set_option maxHeartbeats 0 in
theorem cap_l_8_32 : LevelM cap_T cap_d_8_32 := capStep cap_l_7 (decHints cap_H 93 [0xf2bf5a1df0c00fdb,0xb8df00f0b06fd58d,0xf0b2a1df6a1df0cd,0x5bdb8df0b16f3c9d,0xb5c691df0b26f60f,0x80b46f80b56f73f8,0xfd58df873f80ba8f,0x81f36f73f80b5c0d,0xdf88dbb8f0b840df,0xb5bcf9dfeaf0b3c9,0x1df7af8b73f5b8b5,0xf4df781dfa40df37,0x791dffbca1df3cf6,0x5f82bf60f8b891df,0x2a1dffbb81df66fe,0xf8cf9df471df92f8,0x73f8fb8da1df6f4d,0x84f54f8]) (by decide +kernel)
def cap_d_8_33 : List EntM := decD cap_WS 512 8 [0x6820020e0381a,0x80100406310381a,0x801004066d0381a,0x21580418030381a,0x20780418030381a,0xd0100418030381a,0x110100418030381a,0x680418030381a,0x801004b0030381a,0x801004b2030381a,0x801004d4030381a,0x80100484030381a,0x400484030381a,0xd0400448030381a,0xd0400440030381a]
set_option maxHeartbeats 0 in
theorem cap_l_8_33 : LevelM cap_T cap_d_8_33 := capStep cap_l_7 (decHints cap_H 68 [0x8ea1df8cf9df81cf,0x3f874ff5f8873ffb,0x33f80b8c81df43f6,0xb0b60f991df0b0b,0x5b5bd58df80b0b88,0xf988b8b88bcb8bcb,0xa1df8f91df5dbc6d,0xb63f9890a1df63fa,0x95b1a1dffbfb81f5,0xc85b6df8ab0c2bf]) (by decide +kernel)
def cap_d_8_34 : List EntM := decD cap_WS 512 8 [0x80103c40030381a,0x882040030381a,0xd011c002030381a,0x80112c02030381a,0x8011c402030381a,0x80118802030381a,0x80119c02030381a,0x419c02030381a,0x20789802030381a,0x109802030381a,0x80109802030381a,0x8010d402030381a,0x80115402030381a,0x8010ac02030381a,0x80111c02030381a]
set_option maxHeartbeats 0 in
theorem cap_l_8_34 : LevelM cap_T cap_d_8_34 := capStep cap_l_7 (decHints cap_H 73 [0xef4df8db82a1dffb,0xdf83c9dfdb3c9df8,0xdf5d19f00c84cdd8,0xf5d19f08061f83a1,0xd58df0ba1df84a1d,0x881df9db5b4edb89,0x71df5b5c60fa91df,0x591df281df6f6df6,0xf5b5b0b3b9dffb,0x5a1df06b49f06b6b,0x8000f86a1df000f8,0xf8db8dfe81df0]) (by decide +kernel)
def cap_d_8_35 : List EntM := decD cap_WS 512 8 [0x21e03c02030381a,0x10f002030381a,0xc02002030381a,0x1702002030381a,0x1b02002030381a,0x2302002030381a,0x1f82002030381a,0x2d02002030381a,0x10042a030701a,0x8010042a030701a,0x10042a0c2401a,0x6804500c0181a,0x10045e0c0181a,0x200854920c0181a,0x1005000c0181a]
set_option maxHeartbeats 0 in
theorem cap_l_8_35 : LevelM cap_T cap_d_8_35 := capStep cap_l_7 (decHints cap_H 118 [0xf60fb91df981df,0x2b2b676df771df5b,0xb9df5b5b0b3b9df7,0xb7fb48871dfdd6b3,0x1f76b887a1df88b2,0xdd6b0e88b2b78db6,0x8b0efb840df8839f,0xdb6b86b0e88a1df8,0x6b1e8e91dfdbdb88,0x885b6b888bdb88db,0xf6f4df6b86b0e8fb,0xbca1df8b998ba71d,0xf81df64f8bda1df8,0xb71dfdda2fea1df9,0xfcb43bfa1df9cb8b,0xfd71df2b9b9bc71d,0xff4f19f2b1dffa1d,0x92b0ecbe71d]) (by decide +kernel)
def cap_d_8_36 : List EntM := decD cap_WS 512 8 [0x2158042a0c0181a,0x2078042a0c0181a,0x10042a0c0181a,0xd010042a0c0181a,0x11010042a0c0181a,0x68042a0c0181a]
set_option maxHeartbeats 0 in
theorem cap_l_8_36 : LevelM cap_T cap_d_8_36 := capStep cap_l_7 (decHints cap_H 21 [0xbca1dfa81df381df,0x9cb2b8ba4f0b1dfc,0xb840dfda1df091df,0x1dfb58dfdb291dfc,0xcb8b191df18]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_8 : List EntM := (((((cap_d_8_0 ++ cap_d_8_1) ++ (cap_d_8_2 ++ cap_d_8_3)) ++ ((cap_d_8_4 ++ cap_d_8_5) ++ (cap_d_8_6 ++ (cap_d_8_7 ++ cap_d_8_8)))) ++ (((cap_d_8_9 ++ cap_d_8_10) ++ (cap_d_8_11 ++ cap_d_8_12)) ++ ((cap_d_8_13 ++ cap_d_8_14) ++ (cap_d_8_15 ++ (cap_d_8_16 ++ cap_d_8_17))))) ++ ((((cap_d_8_18 ++ cap_d_8_19) ++ (cap_d_8_20 ++ cap_d_8_21)) ++ ((cap_d_8_22 ++ cap_d_8_23) ++ (cap_d_8_24 ++ (cap_d_8_25 ++ cap_d_8_26)))) ++ (((cap_d_8_27 ++ cap_d_8_28) ++ (cap_d_8_29 ++ (cap_d_8_30 ++ cap_d_8_31))) ++ ((cap_d_8_32 ++ cap_d_8_33) ++ (cap_d_8_34 ++ (cap_d_8_35 ++ cap_d_8_36))))))
set_option maxRecDepth 16384 in
theorem cap_l_8 : LevelM cap_T cap_d_8 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_8_0 cap_l_8_1) (LevelM_append cap_l_8_2 cap_l_8_3)) (LevelM_append (LevelM_append cap_l_8_4 cap_l_8_5) (LevelM_append cap_l_8_6 (LevelM_append cap_l_8_7 cap_l_8_8)))) (LevelM_append (LevelM_append (LevelM_append cap_l_8_9 cap_l_8_10) (LevelM_append cap_l_8_11 cap_l_8_12)) (LevelM_append (LevelM_append cap_l_8_13 cap_l_8_14) (LevelM_append cap_l_8_15 (LevelM_append cap_l_8_16 cap_l_8_17))))) (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_8_18 cap_l_8_19) (LevelM_append cap_l_8_20 cap_l_8_21)) (LevelM_append (LevelM_append cap_l_8_22 cap_l_8_23) (LevelM_append cap_l_8_24 (LevelM_append cap_l_8_25 cap_l_8_26)))) (LevelM_append (LevelM_append (LevelM_append cap_l_8_27 cap_l_8_28) (LevelM_append cap_l_8_29 (LevelM_append cap_l_8_30 cap_l_8_31))) (LevelM_append (LevelM_append cap_l_8_32 cap_l_8_33) (LevelM_append cap_l_8_34 (LevelM_append cap_l_8_35 cap_l_8_36))))))
def cap_d_9_0 : List EntM := decD cap_WS 512 9 [0x4010181408061622d,0x20081408061622d,0x20080c0a0403361,0x4010b80c0a0403231,0x20080c0a0403231,0x2018140806162a5,0x401018c40a04030d1,0x20080c0a04030d1,0x22020080c0a04030d1,0x401018380a040302d,0x200401018380a040302d,0x20080c0a040302d,0x10020080c0a040302d,0x20080c0a0403365,0x40101814080616369]
set_option maxHeartbeats 0 in
theorem cap_l_9_0 : LevelM cap_T cap_d_9_0 := capStep cap_l_8 (decHints cap_H 435 [0xef10d3123cb32131,0x3c1f11aa21ef6921,0xb1136113239b20e1,0x7d1e11b311b31b31,0x1609df1ba21ef1e1,0xe126110c6110e28e,0x10e50e151150e150,0x2991139252515115,0x3131138b11252515,0x3cb0dca21efcbed3,0x4fe13cb31e821ef,0x2f2f0ccb113cb0e2,0x3cbe821ef1122113,0xdfc1fba21ef01fe1,0x20c4a9b0e27e1609,0xbcb320f39b3a424a,0xb1e39b339b39b339,0xb9b0e31b39b39b39,0x39b160df8b160dfc,0x60df0d312f13f20f,0xb33f39b43f62f8b1,0x38b382f9bc3fcb3c,0xd04f39b1b3323f8b,0x372f3f3f320f0e30,0x1b3e38b83cb5b35b,0x9badda21ef7a21ef,0xbcb35f20f96f0b1e,0xbcbe7f9bcb0b34f8,0x9b9b85f9b8b9bcb9,0x9b97fbcbc9b9b65f,0xfd7ff7fa5f47fa9f,0xb9b0b55facfbc79,0xf1f9b9bb3f8b9bbc,0xf1e0b07f17f9b03f,0xf57f0b20f96f0b96,0xc7fbcbc0b96f0b96,0xbc0bc9fbccb0bccf,0xf8b8b87f9bbc0bbc,0x89f9bb50df8bb50d,0xcfd9f28f75f9bb7f,0x5fd3f7b02fbc99f8,0x4f9cf0b45f20fbc1,0x7f2b48fb9fbc96f1,0xdf8b8bc0bbc95f6,0xf9be9f7b0af08fb5,0xf9fa7f18fbcf7b24,0xb0e31b39b39b39b3,0xc20f39b0c8b0ccb9,0x9b0c0c8b0c0c30c0,0xb39b0ccb30ccb0c3,0x130c39b3370f8b38,0x131330e133235b31,0x135b20e]) (by decide +kernel)
def cap_d_9_1 : List EntM := decD cap_WS 512 9 [0x20080c0a04048b1,0x401018142404030b1,0x401018143604030b1,0x401018400a04030b1,0x4010b80c0a04030b1,0x40f0080c0a04030b1,0x10020080c0a04030b1,0x7e020080c0a04030b1,0x1a020080c0a04030b1,0x22020080c0a04030b1,0x20080c0e04030b1,0x20080c0a04052ad,0x20080c0a040518d,0x40f0080c0a040d065,0x40f0080c0a0403065]
set_option maxHeartbeats 0 in
theorem cap_l_9_1 : LevelM cap_T cap_d_9_1 := capStep cap_l_8 (decHints cap_H 350 [0xc5b1135b0e203fe1,0x130db5f112211320,0x9b28c212231344f1,0x921ef35921ef12cb,0xb2f3e921ef78f9b5,0xb70f8b22146139b2,0x3ea21ef139b2c5f8,0xf21346132ea21ef,0x9b3af9bcb9bcb0d2,0x921ef336319b29b2,0x3cbed331a6921ef6,0xf30e13cb31338b0d,0x1ef321e1b5f0e1dc,0x5921ef330c3cbe82,0xb0e0c30d16368f32,0x10cdb1fcf0b0df35,0xcdb0dd5fdb0c210c,0x6e1315b39b5b28b0,0x3a30e11e323cb5b2,0xb5b5b31313ea0df3,0x1e144f2e13138b3c,0xe32ea21ef3cb5b2,0xb05fe231f17a21ef,0xe2d5f0ccb22cb0cc,0x122ac21e0225bcb5,0x1ef1e022ac21b2eb,0x21122be04d7dffa2,0xdc1e0214affd210e,0xcaf3b1b3beb122ac,0xf17df6e0f11df3b,0x26af2e07d2e05af0,0xe1dc10e3b1123b21,0x11b0e1a0e14c15c1,0x1b4c1b01b07d5c3b,0x1b3b0b21ef11be5f,0xb0e1a0e14c15c2e1,0x7d5c3b11ba10101,0xf11b54f1b4c1b01b,0x1b3b0b21e]) (by decide +kernel)
def cap_d_9_2 : List EntM := decD cap_WS 512 9 [0x207804060502065,0x1004060502065,0x10040605021d9,0x220804060502131,0x1004060502131,0x20080c0a040510d,0x40101814240404829,0x40101814360404829,0x401018400a0404829,0x40f0080c0a0404829,0x1a020080c0a0404829,0x22020080c0a0404829,0x40101814240403029,0x40101814360403029,0x401018400a0403029]
set_option maxHeartbeats 0 in
theorem cap_l_9_2 : LevelM cap_T cap_d_9_2 := capStep cap_l_8 (decHints cap_H 417 [0x830df0e13b12c15c,0x8f4c5c14830df1b1,0xba01b01b31a7d5cb,0x6f1b31a2c5c0df41,0x56f14c41ba16f1b0,0xbaa8f431a40b21ef,0x6f1b13cf5f01fe01,0x1b136f46f1b13c2,0x66f1b159515901fe,0xa21ef00fe01b192f,0x132b0032f1b21ef3,0xc3314c61b30c1b3,0xe01b30c1b31361b3,0x3c74f1b13c84f01f,0xf0e01b1a2f64f1b1,0xaf2ac6531df05d0d,0x1df3bcaf6c21df2b,0x5af3e01b6eb131,0x29af661298f9e04b,0x28c026113baaf661,0x8ccf0dfac20206c2,0xde0df2be0df228c2,0x21efe8f3b1b126c0,0x3b20601c0e202279,0xdf3b263b0e2ef0df,0x3b3b23bf3b1c07f0,0x60fd1e0b4b00b1b1,0xb63b0b511df3b0b0,0xf3b0b00bd01df3b0,0x1e11b123b23b4e0d,0xb07d23b130e1215c,0x3b111b94f1b21b01,0xab09d0df3babab1b,0xab03bab3ab7bf0e,0x2acab0ababbbf3ab,0x1217c1c8f1b111b1,0x8f11b21b07c2dc13,0xcb921ef8c02211bd,0x8c28ceb2eb02c026,0x1b126c026c0e26c2,0x2627921ef7e0df4b,0xeb06023c2b921ef0,0xb1c0266223c22eb2,0xb61b13b4b28e0df4,0xb4b0b4bb921ef04,0xb4b0beb4beb0604b,0xe0df4b0b00b4b660,0x1b124b54b9]) (by decide +kernel)
def cap_d_9_3 : List EntM := decD cap_WS 512 9 [0x40f0080c0a0403029,0x1a020080c0a0403029,0x22020080c0a0403029,0x20080c0a1202029,0x20080c0a2202029,0x20080c0a1b02029,0x20080cf20502029,0x20080c0e0502029,0x20080c3e0502029,0x20080c200502029,0x200934060502029,0x20085c060502029,0x200914060502029,0x200890060502029,0x220804060502029]
set_option maxHeartbeats 0 in
theorem cap_l_9_3 : LevelM cap_T cap_d_9_3 := capStep cap_l_8 (decHints cap_H 557 [0xb0101130e12122e1,0x21b01b07d221eb3e,0xf31b4b1155e0df1b,0xb0ad0df3babb921e,0x3bab3ab3abc2f0ea,0xab0ababeb3eb0ab0,0x1214b1b0e11b15ac,0x2eb3eb01020e1312,0x11b6e0df1521b07c,0x6af8c2202ac2c26c,0x101dfac02c298f22,0x2ce0df6c0f0df22c,0xc1b2c12ee0df6c2c,0x921ef2421dfacac2,0xae0df2c222c2ac27,0x101eb0e12c2fe0df,0xc110c0c0e20c106e,0xdf0e1811df0e10c0,0xf12b21ef12ac2521,0xf0df3f0df110e2f0,0x23b2202ac621c114,0xc301dfac0629af62,0x1c8f0df22c631dfa,0xf3bac66f0df6623b,0x226222c1b616a11d,0x3b21ef7e0663b66,0x5bf0df25251152ce,0x125df0df21b5eb12,0x921efee0217bffd2,0xdf2731df4e010fd,0x258f0df2250e250f,0x8f21b51225001df2,0x1226bf401df0e25f,0xc1010e23e101eb2e,0x3220e10c5b1135b0,0x5bf1721df0e12211,0xd0b0b701df1130d1,0x4b0b3b00bcaf60bf,0x1df401df0b0baaf6,0xdf711df901df06f2,0x660b3b0b931df831,0xdf2a01dfac6b01df,0xdf3bae0df8bf331,0xd1b616c01df663f,0xdf6e07dee0663b6,0x238c8cac1f0df3be,0xb3eb133b31123b31,0xe031bbf3411df3b1,0xf1e0f921ef0e0edb,0xc2f0df3ce0dfa31d,0x333b338d3b30c23a,0x21df3611df3b1b31,0x2505223250e233b9,0xd3b32250235b250e,0xb33252527921ef28,0x225911df21b51333,0xc0e21e101eb4e13,0xe1220c6110c1013b,0x11d11df0e1261120,0xf03a21efee0113b6,0x1b3ac1b3132c0032,0x1b31361b30c33126,111372]) (by decide +kernel)
def cap_d_9_4 : List EntM := decD cap_WS 512 9 [0x22d804060502029,0x207804060502029,0x3001004060502029,0x801004060502029,0x1e01004060502029,0xd01004060502029,0x1101004060502029,0x1004060702029,0x20080c0a04030cd,0x100c0a04030cd,0x40101814240403101,0x40101814360403101,0x401018400a0403101,0x40f0080c0a0403101,0x1a020080c0a0403101]
set_option maxHeartbeats 0 in
theorem cap_l_9_4 : LevelM cap_T cap_d_9_4 := capStep cap_l_8 (decHints cap_H 521 [0xb3b21ef5128c5212,0xb01b3135b2521621,0xb21ef1528d61b501,0x5801df33156f0f12,0x1b5b11df1b31361b,0xb830df0e13b1215c,0x5c031df25c168af1,0xf61b301b01b3137d,0xf1bac1b3132ce11d,0x3615bf1261b35f0d,0x9fe01b3c11df1b31,0x7f0df3b212de0df0,0x1df3b3b122ac3b2,0x1bbf3be01df3b3bd,0xfafae01bdceb1dc1,0x9bf731df2e076f,0xdfa921ef1e0a31df,0x8d6f0df8d0c8dee0,0x11df0c28dac9f0df,0x11dffbf09fb01dfe,0xc921dfabff01df0,0x321df10cb21df0cf,0x2051e250e250e21b,0x25028d8d228d8d25,0xdfc01df0e250e252,0xb511e25111df2621,0xc2f33bab4afabab1,0x353f88fdaf3bab3b,0xab3ab131df6bfab0,0x1df30abfbf09fab3,0x3b34f0df3fe0df92,0x3323acaf0df621df,0xc1217c1b31333b3b,0xd0df1b16930df11d,0x137c4bf22c0bf1bd,0x1b301bb21df0cf63,0xf11b3ac1b263132c,0x1b3211df3363701d,0xe2d21df9bfde011,0x21df031df22e21df,0x3e12e04bf2131dff,0xe12202fe020022e0,0xfebf341df0e10e20,0x1212e029f0e1241d,0xdf2e0441df1341df,0x1df7e0a20df00a20,0xdf141df2f31df2e3,0xdf29b59b0eb9b541,0x8b8ceb9beb06ce31,0xc6cceadf9b8a21ef,0xdf4b4c1d1f6c6c06,0xb8b1d9be921efb41,0x4bf31df28b504b49,0xa21ef4beb4beb04b,0xf4b1c043c985df48,0x44b4c18b4b3cc41d,0xb141dfebf0b4b0eb,0x5df44beb4beb00e4,0xbdbf4b0b00b40b98,0x3ba41df19b3c4b54,0xf4c5c221341df1e1,0x10115b01efa6a21e,0xb25c05c05c5c1eb0,0x3b4b3b15941df3b8,0xb541df241dfab4ba,0xfa8a21efc2fab0e4,0xbabeb0ab04abcead,0x3b158bab0a]) (by decide +kernel)
def cap_d_9_5 : List EntM := decD cap_WS 512 9 [0x22020080c0a0403101,0x200830060503172,0x20080c2c050336e,0x20080c2604030ea,0x2078042604030ea,0x42b0080c0a04030ea,0x30020080c0a04030ea,0x20080c2c05030ea,0x2008300605030ea,0x200830060503372,0xd01004060502376,0x20080c260403026,0x401018c40a0403026,0x30020080c0a0403026,0x20080c2c0503026]
set_option maxHeartbeats 0 in
theorem cap_l_9_5 : LevelM cap_T cap_d_9_5 := capStep cap_l_8 (decHints cap_H 270 [0x41df841df129f1e1,0x5df38a21ef4c7c07,0x7c07c4ceb0101198,0x40b7a21ef3b9b58b,0xdf4a6f6a6f0b2b0b,0xdf4b4b9cbdf4b9cb,0x78b4b8c2b8c0bd85,0xb4bd6bd1c48b991c,0x1cdb01ef2d5df1e4,0xb28b72b8b04b1c4b,0xadfa28b22f841b38,0x8b3b8bd1fec43bce,0xf22f3b27d941df8b,0xbd1f3bec420e3b22,0xa41df10985df3033,0xceadf4b0fe1dfcc,0xb8b97b41df5a1f1d,0x4b8b4c02df68b8b2,0xc985df40e4ba02df,0x1df8b3bd1f4b1c41,0xf60b0b2b0b8b0bc4,0x4bd12df4b0b4722d,0xb4f40b4b985df44b,0xbf0bb4f9b3bb4fcb,0x40ba22df51f0b0bd,0xd5df2e4b4bd6bd0b,0x31df0b0cbcb4b0b2,0x313b3383f30ababd,0xb84a2ac72b2cbfab,0x707df31b33b22c23,0xeb03305e0df2ec26,0xf6e0df707df985df,0xb0707df8c7b08c13,0x448b2b1c977e0dfe,0xb1c4b2cb02df4b1c,0x4b6707df64b4b1c4,0x8e0df1c4b1c]) (by decide +kernel)
def cap_d_9_6 : List EntM := decD cap_WS 512 9 [0x200830060503026,0x401018400a1202026,0x4012680c0a1202026,0x4010b80c0a1202026,0x60020080c0a1202026,0x10020080c0a1202026,0x1a020080c0a1202026,0x20080c0e1202026,0x200914061202026,0x4012680c0a8d02026,0x4010b80c0a8e02026,0x401018400a2202026,0x1a020080c0a2202026,0x1004061302026,0x10020080c0a1b02026]
set_option maxHeartbeats 0 in
theorem cap_l_9_6 : LevelM cap_T cap_d_9_6 := capStep cap_l_8 (decHints cap_H 148 [0xb0b42b0b40b51f0b,0xb4b0b4b0be12df4,0x1df4b6707df64b4b,0x171df9e0df0b3be4,0xfae0df1d2551df26,0xe0df8cdd7df5b01e,0xe0df3f58df59fedb,0x8c1ddc2c3b59edfc,0x871df2de0dff41df,0x61df2c361df271df,0x2f2ee0df051df1d2,0x10f2c08c20fe0dfb,0x1dfac22271df6c6c,0xd7df1d0f0df223b6,0xf3b3f58df1d5b8cd,0x5b01ef3b2f1d1db2,0xdf2f0df3ed1f0df3,0x51df4cfd51df1471,0xf0f3113f0dff0f26,0x632ac2ec24f0df2c,0x1b3ec761dfac2c3b,0xac631b32c151df63,0x25f0df94f31b3633,0xf0df2a0bdf1cf39f,6]) (by decide +kernel)
def cap_d_9_7 : List EntM := decD cap_WS 512 9 [0x300080c0a1b02026,0x20080c0e1b02026,0x1e01004061b02026,0x10020080c0a5302026,0x1a020080c0a5602026,0x20080d580502026,0x20080d1e0502026,0x20080d5a0502026,0x20080d200502026,0x1a020080cf20502026,0x20080c380502026,0x20080cae0502026,0x20080c4e0502026,0x20080c2c0502026,0x401018400e0502026]
set_option maxHeartbeats 0 in
theorem cap_l_9_7 : LevelM cap_T cap_d_9_7 := capStep cap_l_8 (decHints cap_H 228 [0x2513b2a71df3b1c0,0x49fac1c02207f0df,0xf0df1e25bac1cf1c,0xf81df68d42fc0f68,0xf42f63b2a0bdfc0f,0x1df39f1c42fc0fc0,0xdf383f9f0df8d67,0x125026c00e208caf,0xbf0df2fd2061df63,0x6c0228c28c1c11ef,0x2dc63eb02208c8c2,0x1e201c11efcf0df,0xfdf0df231365061c,0x3b021c026221c11e,0xf5cfef0df2063eb3,0xc7bf583f0597df5c,0x2502026c6c00e208,0x51df2161df63121d,0x6c2c6c08c001df23,0xc5b06c02c871df6c,0x1df6c261df63102a,0x661cac61c00e2010,0xf23d3136c0f65060,0xb1c2c1c1c01c1cf8,0xc39f661c3b1c49fd,0x6313251df8d01c02,0xc71df10f301df1c0,0x401df351df565ac]) (by decide +kernel)
def cap_d_9_8 : List EntM := decD cap_WS 512 9 [0x1a020080c0e0502026,0x20780c3e0502026,0x110100c3e0502026,0x20080cdc0502026,0x4010600c200502026,0x4011400c200502026,0x10020080c200502026,0x3c020080c200502026,0x300080c200502026,0xd0080c200502026,0xd01004200502026,0x20080cd60502026,0x20080c1c0502026,0x10020080c1c0502026,0x20080c880502026]
set_option maxHeartbeats 0 in
theorem cap_l_9_8 : LevelM cap_T cap_d_9_8 := capStep cap_l_8 (decHints cap_H 183 [0x1df5ac0d71df10f0,0x8df390f2116bf545,0x5f15bf1390ffc321,0xf1701df1315b211b,0x3135523023308c44,0x6091df801df26336,0x1df901df86ff61df,0xf191df0ba01df618,0x81dfb01df40f8d2c,0xb0c01dfa1f42f55,0xb313b3b681df3b0b,0xb5b33f5fdfd01df0,0xa1f3b40f781df3b5,0x6961df3bf5fdf01f,0x1e0b001fa1f640f,0x631f41df52c0b0b,0xecf3be01df0b3b3b,0x291dfb71df1e0b0,0x3b0b381dfe71df0b,0x51df2e61df52c0b,0xdf5b751df000b631,0x57f35ff01df0b851,0x8da4f2cf391df0b,0xf011df951dfa51df,0x2528d8d00e208c45,0x51df2ac63121d252,0x111df2c]) (by decide +kernel)
def cap_d_9_9 : List EntM := decD cap_WS 512 9 [0x20080c620502026,0x200ab8060502026,0x200a44060502026,0x200938060502026,0x200830060502026,0x200960060502026,0x2009e8060502026,0x200964060502026,0x1101090060502026,0x23d804060502026,0x215004060502026,0x21a804060502026,0x100207804060502026,0x1a0801004060502026,0x460801004060502026]
set_option maxHeartbeats 0 in
theorem cap_l_9_9 : LevelM cap_T cap_d_9_9 := capStep cap_l_8 (decHints cap_H 257 [0x6312c52c3305b330,0xf12f3211dfd8f331,0x60b00e0b00bdb01e,0x1ef411df0b313065,0xb00b60bdb01efdb0,0xdf0b063eb00b52c0,0xb00e0b0f4f3b511,0xbdf265660b381df6,0x611df0b3d3130688,0xcfc71df1e0b00b0b,0xf52c2cf660b3b0b3,0xb06315b00b2071d,0xd32307d2101711df,0x36114cf1251b31b1,0xdf68d00e20811df1,0x133642f652656881,0x3f5b3093f911df23,0x31693f3b52c2c309,0xf21ad1a11df3b36,0xfcad31f150fadad5,0x13365563d8d00e20,0x1df3b3b0b11df233,0x1316563df51df0a6,0xd210101c11df3b33,0x1b116152f7fdf307,0xdf0591df1d11df13,0xe51df5b1751df151,0xab691df0abe11df3,0xab09f30851df40f0,0xabf951df791df0]) (by decide +kernel)
def cap_d_9_10 : List EntM := decD cap_WS 512 9 [0x220801004060502026,0x720801004060502026,0x1801004060502026,0x2e01004060502026,0x1a1e01004060502026,0x3f01004060502026,0x9201004060502026,0x2301004060502026,0xd04004060502026,0x1104004060502026,0x20080c0e1c02026,0x20080c0e2702026,0x20080c200702026,0x207804060702026,0xd01004060702026]
set_option maxHeartbeats 0 in
theorem cap_l_9_10 : LevelM cap_T cap_d_9_10 := capStep cap_l_8 (decHints cap_H 233 [0x1ad0577df891df1,0x1df0c991df7c0cf3,0x61dfb61dfdc08c32,0x52c2cac3b261df03,0x21dfe8f3132551df,0xdf51b20c00c21014,0x21df1e13b51df651,0xcc51dfa1facc0f25,0x305b21010621df5a,0xbab721df1e10e352,0xab3eb358c8c2c30a,0xab3152cab3030bbf,0xdfd71df2eab921df,0x51df5bab0ab3ba91,0x7cdbfbfab0ab05ba,0x7c0db5bb91dfdb7c,0xf7c01050f0c15b5b,0xe6c06c028c20b21d,0x1df461df22981df0,0xdf2561df221d25c6,0x9fa81df1c0220d21,0xfc81dfb81df1c1c4,0x23dc0f25225b461d,0x1df0b00b0b0e21df,0x61df191df0b3cf09,0x5b5b2561df286f54,0xc7d2f21df0b961df,0x2591df5c05c06cf5,0x1dffc225661df5b2,0xab0ab0031df25ba6,0xab0a91df691df0e,0x2961df5b5861dfab,0x131dfab5b]) (by decide +kernel)
def cap_d_9_11 : List EntM := decD cap_WS 512 9 [0x1101004060702026,0x2008a0061002026,0x1004500302026,0x1004061602826,0x801004060702826,0x200830061002826,0x1004180302826,0x8010042e0302826,0x4008020303826,0x20080c0a120213e,0x20080c0a1b0213e,0x20080c20050213e,0xd0100406050213e,0x20080c2005021f2,0xd010040605021f2]
set_option maxHeartbeats 0 in
theorem cap_l_9_11 : LevelM cap_T cap_d_9_11 := capStep cap_l_8 (decHints cap_H 314 [0xc0b91df891df7c7c,0x4bf2ad225b5b2527,0x91df6f61df63b3b6,0x331df3b63b6686fd,0x2523b230df2652e2,0x56523b662528d662,0x1cfd1cdb2c8bf266,0x9fdb2ca71df3b63b,0xf81dfdb662c3b2c4,0xdb39f66db3b771df,0xe0631df3bf663b66,0xcdb1cf0edb271df2,0xbdb3bdb10f671df2,0xdfd71dfac39fdb6d,0x3b3b6731df0dbb71,0x91dfd91df6181df6,0xd0b831df3b63b66c,0x81df3b6fd0b3b0bf,0x1df371df3b171df6,0xdf66471dfe91df28,0x3b660d3be71df581,0x62cf66081df781df,0x3b0e0931df4e0df6,0x3b63bdba4f3b3bed,0xa31df05b381df2cf,0x81df0edb981df7e0,0x49fe81dfdbc81dfb,0xdf191df591dfdbdb,0x1df391dfa91df691,0xdf891dfdb791df29,0xc09bf0991dfdbb91,0xdf6312b2b0bd28c6,0xc084f6c2b1d32f91,0x62b0a1df62b0bd63,0xb074f3cc0f62313,0x261a1df60b00bbd6,0xbd364f0b63313c6,0x316332b30abab303,0x9cbdfa6f650a2fab,0x156562a1df60b00b,0x5030a6f366f0b633,0xfab316352c30abab,146]) (by decide +kernel)
def cap_d_9_12 : List EntM := decD cap_WS 512 9 [0x21a80406050237a,0x20080c20050222a,0x20080c26040306a,0x20080c0a120206a,0x20080c0a130206a,0x100406130206a,0x20080c0a1b0206a,0x20780c3e050206a,0x20080c20050206a,0x21500406050206a,0x10020780406050206a,0xd0100406050206a,0x20780406070206a,0x20080c260403176,0x30020080c0a0403176]
set_option maxHeartbeats 0 in
theorem cap_l_9_12 : LevelM cap_T cap_d_9_12 := capStep cap_l_8 (decHints cap_H 278 [0x4cf7fdfa07d4c0e1,0x660b07af1a41141a,0x3c65a1df60b00b0b,0x2b3beaf0b63313c6,0x841b31b1ba8b22f7,0xb1ba3b22f2c22f3b,0x4f3bec3b4707df31,0x316c6c02c28c6c05,0x5f6c2c1da2ca1df4,0x70f01b1b4c2c4c0f,0xcda1df43112c4c2c,0xc3b06f4c4c431ba2,0x41b31b1ba3bdc2ce,0xecfa1df6a1df2c3b,0x31ba2c7a1df431ba,0xfe5f34a4a38a1df4,0x1df41c03c663c016,0xf3cc0f4231a43c1b,0xdfa90f4cf47df126,0xb056f1a90ffca218,0x2b1df40b00b0b660,0x1b46f0b4a313c424,0x1df00b1df3b3b01b,0x8f3b331a14243dba,0x1df7a1df03b1df1a,0x5c0dfaaa1df5b19a,0xaa2ca0ababa0a033,0xc7d5c25c36faba14,0xc3b1df5c05c06cf5,0xfc24c2ea1df5b4c4,0x72b4b8f5c5b0b1df,0x5df42643b34a483f,0xf5dfec0f]) (by decide +kernel)
def cap_d_9_13 : List EntM := decD cap_WS 512 9 [0x20080c0a1202052,0x20080c0a1b02052,0x20080c0a5302052,0x20080c200502052,0x10020080c200502052,0x20080c1c0502052,0x10020080c1c0502052,0x207804060502052,0x100207804060502052,0xd01004060502052,0x2301004060502052,0x1101004060502052,0x3901004060502052,0xd04004060502052,0x1104004060502052]
set_option maxHeartbeats 0 in
theorem cap_l_9_13 : LevelM cap_T cap_d_9_13 := capStep cap_l_8 (decHints cap_H 217 [0x7b4b4c12b2b026c0,0xb2b023c3c081d3c8,0x84c13b4b2bdb1df4,0xdf82b00e1c0c0f4b,0x3b81ced10f82bdb1,0xb00e0b07b04b9d1,0x13c4b3c4b0c1df4b,0x2b4c1df4b3bab1df,0xfeb1df1e0b040f9d,0xc1dffb1df0b05c1d,0xccb1df3c80b3b0b0,0xdf000b4bbb1df183,0xdf14f47f7b81f6b1,0xcf7b7b09d2b2b6c1,0x5c07d5c10100e19,0xfc113c5b1df3b85c,0xb1df807c1df07b4b,0x7bab7b9b1df7b16,0xb7b87b07bab7b07b,0x7b17b82bab7b14b3,0x87b7b07b4c101011,0xb7cad117b7b1df7b,0xdf7b8dbed8c1df82,0xdf8ab7babab7b8b1,0xb7b81f7b0ab3b9c1,0xdf87c7b7cdb07b07,0x10e7b0db1c1dfac1,0x1050f7b]) (by decide +kernel)
def cap_d_9_14 : List EntM := decD cap_WS 512 9 [0x801004060702852,0x8010042e0302852,0x4008020303852,0x30020080c0a040337e,0x3f01004060502382,0x20080c0a12020a6,0x20080c0a1b020a6,0x20080c0a56020a6,0x1a020080dc205020a6,0x20080c2005020a6,0xd0080c2005020a6,0xd010042005020a6,0x2078040605020a6,0xd010040605020a6,0x23010040605020a6]
set_option maxHeartbeats 0 in
theorem cap_l_9_14 : LevelM cap_T cap_d_9_14 := capStep cap_l_8 (decHints cap_H 212 [0x810f1e8db8db81e0,0xdb1df82b4b2bdb2b,0xd2b00b4f88eb1df8,0xb2b4b2bdb2b3b3be,0x6e0ed1c1df0c1df2,0x82c1dffb2bdb2bfb,0xf7c1dfdb83c1df2b,0xf6c1df9c1df84c1d,0x8dbac1df8db85c1d,0x38307b4c17b8c1df,0x316c6c026c00e11e,0xc08f7fdf81da87b4,0xdf3cdc1df41c0823,0xf03dc0f4831a460b,0xbdffbfb083f83fc2,0xdf87b8a7b431a860,0xb40b0ac2f83fd85,0x43c44ec1df40b00e,0x5b5b3b6f4a43183c,0x1fa1f440ffc1df4,0xa1f4440f4fbb6f3b,0x7d5c10100e1401f8,0xbc1dfa8f7fdfa0a0,0x8a07bab3a4fc411a,0xa14a8ab3a14aa]) (by decide +kernel)
def cap_d_9_15 : List EntM := decD cap_WS 512 9 [0x11010040605020a6,0x5a010040605020a6,0xd040040605020a6,0xd010040607020a6,0xd010040605022ca,0x23010040605022ca,0xd0100406050238a,0x401018c40a04030ca,0x20080c0a12020ca,0x20080c0a1b020ca,0x20080c0ab3020ca,0x20080c2005020ca,0x20080c6205020ca,0x11010900605020ca,0xd010040605020ca]
set_option maxHeartbeats 0 in
theorem cap_l_9_15 : LevelM cap_T cap_d_9_15 := capStep cap_l_8 (decHints cap_H 215 [0x1a338307b4c10101,0xdfa8a0a07b5b3ad1,0x8ab7bababfc4acc1,0x60bdf7b0ab40d1df,0xf80eab07b07b7b5b,0x5b3cfbab0ab00d1d,0x7baba0a035b4cfb,0x3a1a82b3a14aa8a,0xa58c8c8a07bab50a,0xf3f985df30330a14,0x7b6316c6c028c6c0,0xdf61c0863c081d32,0x62313660bdf3c1d1,0xcfb01b4c4c03dc0f,0x7b3816313860bdf4,0xdf60b00b0b60b03d,0xe3063313c6262d1,0xf0e316318383305b,0xad50f4c1f9dfad72,0x303fcad31f50fad,0x316338307bab3]) (by decide +kernel)
def cap_d_9_16 : List EntM := decD cap_WS 512 9 [0x11040040605020ca,0x11010040607020ca,0xd0100406050238e,0x20080c0a133901a,0x100406133901a,0x20780c3e053901a,0x21500406053901a,0x2008380a120201a,0x2008c40a120201a,0x4012680c0a120201a,0x4014a80c0a120201a,0x42a0080c0a120201a,0x4350080c0a120201a,0x22800c0a120201a,0x20080c70120201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_16 : LevelM cap_T cap_d_9_16 := capStep cap_l_8 (decHints cap_H 217 [0x5b3d1df87c7b7cdb,0xf7b17b60bdf7b0db,0x3d1df87c7c201050,0x3ad4c25b5b24c7c0,0xa14aa8a07baba0a0,0xd2c5d6b1bdc2cdc0,0x1ba2cfb431ba95d5,0x3bdc2cec3bfcfb43,0xc5d5d2c3b431b1ba,0x31ba2c5d5d431bae,0x47df33fc4a4a3fb4,0xca218dfcb90fcbaf,0xb00f3b0a6f1b90ff,0xf334aa49400f00f6,0x82b9b2b051df8c20,0x1df59b5cb9b302df,0xdf9b53e1df7b9b0e,0x8c20f87f9b9b8f58,0x1d357b3535cbcb2c,0xdf2c5b01ef82f9b8,0xdebdf8ceadf8cdd7,0x6cf7fdf1dbe1df27,0x6c6c02c8c20dffdf,0x6f8b1d32fe1df631,0x5d2fbfb9979928cc,0x2afbf0f2fb]) (by decide +kernel)
def cap_d_9_17 : List EntM := decD cap_WS 512 9 [0x40f0080c0e120201a,0x200a5806120201a,0x4012680c0a8d0201a,0x4014a80c0ae40201a,0x4012700c0a220201a,0x42a0080c0a220201a,0x20080c38220201a,0x401018400e220201a,0x20080cdc220201a,0x3c020080c20220201a,0x20080c88220201a,0x4350080c0ae50201a,0x42a0080c0a130201a,0x40f0080c5a130201a,0x40f0080c0e130201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_17 : LevelM cap_T cap_d_9_17 := capStep cap_l_8 (decHints cap_H 116 [0x38cfb9340df10f6c,0x1d1da1d1d70d0e39,0xa8ceadfa2c5b01ef,0xf54e1df6e1df72b,0xe1dfee1df788adff,0x2deadfc6f8c5f0fc,0x3fc1d8b25d8b2979,0xfaf1df72b8b28f0f,0x6f8c8b58f1dff58d,0xf3f0f7f0f0e393c,0x4cfff1df402df63f,0x20e922c6f8c21bdf,0xc82731d42002df8b,0x27de1df27af7fdf4,0xd1df5d7d10f6a1df,0x1df5d7d10f4ca5d4,679245]) (by decide +kernel)
def cap_d_9_18 : List EntM := decD cap_WS 512 9 [0x20080c3e130201a,0x20780c3e130201a,0x20080c20130201a,0x20085c06130201a,0x20089006130201a,0x21500406130201a,0x10020780406130201a,0xa4020780406130201a,0x3c020780406130201a,0x80100406130201a,0xd0100406130201a,0x20085c06e60201a,0x6f0080c0a1b0201a,0x300080c0a1b0201a,0x22800c0a1b0201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_18 : LevelM cap_T cap_d_9_18 := capStep cap_l_8 (decHints cap_H 211 [0x63a340e37325b332,0x90f5baf47df368f3,0x68b2490ffc218dfa,0x8b502df42b45f1df,0x348b4cf002df48b7,0x2b2bed3a3bd1f4a6,0xd1b24a4a3a7459fa,0xdf350df722b470fb,0xd1b3bad43fca421a,0x73d2b47d6f1df24b,0x4aa41b9d1dfbd1df,0x5d332df3b7a1df33,0xad1df87d1df5d1df,0x1dffcc0ffb8a1dfa,0xdffcfb4cabd1df9d,0xdf83b151df3babd1,0xb5d4432df82b25b1,0x8a6d1df88b887842,0xc1dfa3b338d1df82,0x1fa34aa7aec85bab,0x3a74a2b2bed3a3bd,0xa02df4b1c83c0a4a,0xb1c82051f5df4b3c,0xc0620514b2b02df4,0xf6231363cc02df61,192]) (by decide +kernel)
def cap_d_9_19 : List EntM := decD cap_WS 512 9 [0x40f0080c0e1b0201a,0x4013400c0a560201a,0xb40100406560201a,0xd0100406b00201a,0x20080d1e050201a,0x20080dce050201a,0x20080dd0050201a,0x20080d20050201a,0x20080c7c050201a,0x20084038050201a,0x4620080c38050201a,0x40f0080c38050201a,0x20780438050201a,0x40f0080cae050201a,0x4010184070050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_19 : LevelM cap_T cap_d_9_19 := capStep cap_l_8 (decHints cap_H 208 [0xffb5b797dd32df3c,0xbdf5b8ca8c1e3783,0x1dfa3b331d42faa0,0xa34aa7a5b7b5bacc,0xb06c08c28c1c11ef,0x8c8c72b6b0e26ce,0xc1c11ef7b47eb052,0xc4072b6b0e6ceb08,0x3c43ceb07eb31054,0xf05317eb4b072b6b,0x3c021c11ef5cf5c,0x9b072b6b26223ceb,0xfeb05cf5cf057eba,0xb22df8bcb251df20,0x9b6b7cb42b79b76b,0xcd1df6b6b9b4316b,0x2bcb351dfdeadf8c,0x58bb2f9b59bb4f9b,0xcdd1df40f7b9b59b,0xd296c228bfc1d296,0xadf4c2218c90f8b1,0xdf222b340df7d2de,0x1ef6cd6ffc154d1,0x50b802dfa2272918,0xed1df5e1df1f0f]) (by decide +kernel)
def cap_d_9_20 : List EntM := decD cap_WS 512 9 [0x401018412e050201a,0x40f0080c3a050201a,0x20080c3a050201a,0x40f0080c5a050201a,0x40f0080c2c050201a,0x20080ca8050201a,0x20080d28050201a,0x1a01018400e050201a,0x401018c40e050201a,0x42b0080c0e050201a,0x30020080c3e050201a,0x22580c3e050201a,0x23880c3e050201a,0x21580c3e050201a,0x10020780c3e050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_20 : LevelM cap_T cap_d_9_20 := capStep cap_l_8 (decHints cap_H 182 [0x7da10f4c2b420b2b,0x2ec2eb01e25d2a5d,0x7fb5d76b5d6b210f,0x2fb0e2fb6b26b75d,0xd10f70ffc7b43515,0x2df1ca225b72a5d7,0xafbcd1df72497dd3,0xb76bcc451dfeb08c,0x5ccfbcc6bcc6b78f,0xe2eb0c6ffb7b531a,0xb6b26b78fbfb76b0,0xad23d15bb5a9b22f,0x40fe0cdfe02df10f,0x62f9b59bcb5710f,0xfcc5fbdd1df5710f,0x2338c78f2a1f31b2,0xdf3218df730b11ef,0xef218df218df121a,0x1ef2335921ef5921,0xfea21ef93fa470b1,0x2fdfcb320f3ea21e,0x2df190f90f1490fe,0x9b90f104]) (by decide +kernel)
def cap_d_9_21 : List EntM := decD cap_WS 512 9 [0x20080dd2050201a,0x200840dc050201a,0x4011000c20050201a,0x4013300c20050201a,0x30020080c20050201a,0x5c020080c20050201a,0x6f0080c20050201a,0x300080c20050201a,0x1a080080c20050201a,0x22080080c20050201a,0x180080c20050201a,0x2e0080c20050201a,0x1a1e0080c20050201a,0x221e0080c20050201a,0x3f0080c20050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_21 : LevelM cap_T cap_d_9_21 := capStep cap_l_8 (decHints cap_H 139 [0x314715736bcb3eb0,0x6b2f656cb68c2af3,0x912df0b3a1f63565,0xf31f0b7e1df00f12,0x9e1dfee1df15a12d,0xdccb12df31f8b4cf,0x601ef2c12df4a1f1,0xdf4b1e0bb6f04cf3,0xfb6f4b4bf4bdfd12,0xb0b6faf5fdf1f5d,0xba14b4be12df4b1e,0xdf40ff12df142df3,0xf022df242df0b750,0x51dfa1f8c0b31f70,0xb79b122df9b2bcb5,0xa1faa1f8b1d4a1f9,0xf8b2b8f1df651df1,0x22df4cfa18b7222d,0xdf422df9b42fa1f3,0xbcb3320f8b31f88a,0xf9bf5fdf522df9bc,0x1fa01f101]) (by decide +kernel)
def cap_d_9_22 : List EntM := decD cap_WS 512 9 [0x22800c20050201a,0x20080dd4050201a,0x20080cd6050201a,0x4011200c1c050201a,0x4011000c1c050201a,0x4470080c1c050201a,0x40f0080c1c050201a,0x1a020080c1c050201a,0x46020080c1c050201a,0x22020080c1c050201a,0x72020080c1c050201a,0x1a080080c1c050201a,0x22080080c1c050201a,0xd0080c1c050201a,0x2078041c050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_22 : LevelM cap_T cap_d_9_22 := capStep cap_l_8 (decHints cap_H 191 [0x26722df60b00b620,0xb6b52eb063313c6,0x58f9b7b74310e57,0x70b0b6b0e0b20feb,0x8f9b7b3b04bb19b5,0xcfc00f124342df3,0xdf0b8cfadfc1e1df,0xf00f120b912df442,0xfd1df2e1df0c8e1d,0x6542df0ba7f31f0b,0x5f60f5b9b102df0b,0xb20b59f4642df0b6,0xdf0b89f01f9b5c18,0xf0b75f7bacc44742,0xdf0b24f7b9d4842d,0x1f30b7b20bbb942,0xf6a42df0b99fad7b,0x1ff9f7b01f7b9d59,0x312dff12dfb42df8,0xfc42df0af0b750df,0x1f7b70f412df022d,0x5bb6f18f0b31f7b0,0xf9bcbd42df8bcb5b,0x9bcbc0bdf4cb622d,0x751df128f9b01f8b,0x60f20f9a1df950df,0x12df7de42dfd02df,0xf8cf1df2b60f60f0,0xc60f19b6d1df5d1d,0xb7f97f7bf]) (by decide +kernel)
def cap_d_9_23 : List EntM := decD cap_WS 512 9 [0x1002078041c050201a,0xd010041c050201a,0x23010041c050201a,0xd040041c050201a,0x20080cee050201a,0x5c020080cee050201a,0x4eb0080c88050201a,0x40f0080c88050201a,0x30020080c88050201a,0x1a020080c88050201a,0x22020080c88050201a,0xd0100488050201a,0x20080c62050201a,0x10020080c62050201a,0x3c020080c62050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_23 : LevelM cap_T cap_d_9_23 := capStep cap_l_8 (decHints cap_H 155 [0xfd1df8f42df6b1df,0xbb6f851df08f7b7b,0x12df052df8fb20f7,0x487bdf1df7b7bfb1,0x1dfd9fa9f7b01f7b,0x7b89d2b2b20f7b95,0x1dffbbcf55f7b01f,0x52df8fb7bb6f7ba5,0xbef1df7bfb212df1,0xb0e9facf7b7b01f7,0x9b572b6bcbb51dfe,0x8b227f9b7b74bb15,0x5228b1d693c37f7b,0x9b1dccfc8b1d493c,0xb8b1dbb3ca443c7b,0x3cc51df8c50f9b39,0x2458cc940fcc3c7b,0xb57336bcb320feb0,0xb1df25f0e314bb19,0xf30b7b0d2b252df7,0xf9b59b42f5c3f340,35]) (by decide +kernel)
def cap_d_9_24 : List EntM := decD cap_WS 512 9 [0x20085c62050201a,0xd0100462050201a,0x20080cda050201a,0x10020080cda050201a,0x200a4406050201a,0x2079cc06050201a,0x24c1cc06050201a,0xd0093806050201a,0x230093806050201a,0x42b0083006050201a,0x40f0083006050201a,0x1a020083006050201a,0x22020083006050201a,0xd0083006050201a,0x200bb006050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_24 : LevelM cap_T cap_d_9_24 := capStep cap_l_8 (decHints cap_H 198 [0x80d6bcbed320fd1f,0x40f5b20f3333f0e3,0xb320feb004f33483,0x1e34319b570e36bc,0xb2b352df8b1df05f,0x1efe3f37b30b7b2,0xeb00b00bdb01efdb,0xb570b6b0b64b0b,0x1190f52f3b04bbeb,0xf1a4aa59fa90f2ed,0xe821efe821effc90,0x32f90f2bedabdd1f,0xa33a21ef3da57bdf,0xa622df4cbcb5cadf,0x5cadfa33da88bdf4,0x2df0b3d88bdf442b,0xb30bcb202df60b45,0xb240bd7fdf552df0,0xf652df0ba0b160f2,0xa7bcc40bf12df4b4,0x22df752df0ba0b7b,0x4bcbad30b7b260b0,0x2dfe02dfcb8b5b5b,0x9bcb4cb5bcb49b85,0xcb36b3cbed3eb0cb,0x3d14bb16b3570d]) (by decide +kernel)
def cap_d_9_25 : List EntM := decD cap_WS 512 9 [0x200bb406050201a,0x30020085c06050201a,0x5c020085c06050201a,0x207a5806050201a,0x200bb806050201a,0x2009b006050201a,0x10020096006050201a,0xd009e806050201a,0x42b008a006050201a,0x10020096406050201a,0x200bbc06050201a,0x2009a806050201a,0x200bc006050201a,0x20090806050201a,0x200ad406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_25 : LevelM cap_T cap_d_9_25 := capStep cap_l_8 (decHints cap_H 211 [0x572b332bed3eb0ed,0xb4ed2b59f34316b3,0x211acb4e1df2ba9c,0x23eb0fc1450ea90f,0xf5cf15717325736b,0x1dfd51dfeb0c6f5c,0xdf658b578b2b6baf,0xd4f8b74bb579bff1,0xb7b8b281d4952df1,0x4922df45bcca31a8,0xdf3b58b8b58b3ca5,0x97b8bcca0bdf4a52,0x2571d3236b23eb0a,0xb015cf5cf15bb573,0x6ba6b59fa7d2ed1e,0xffca4151457a7a4a,0x7a4a7d2bed3eb0d1,0xc3eb0d1fa4a5457a,0xa1445745ba6b93fc,0x93f2bed3eb0d1fa5,0xa5a14574a]) (by decide +kernel)
def cap_d_9_26 : List EntM := decD cap_WS 512 9 [0x30020089006050201a,0x1a080089006050201a,0x1a020088006050201a,0x46020088006050201a,0x1a080088006050201a,0x20788006050201a,0x10020788006050201a,0x110108006050201a,0x390108006050201a,0x110408006050201a,0x300200bc406050201a,0x1a020099806050201a,0x110119806050201a,0x2079a006050201a,0x11011a006050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_26 : LevelM cap_T cap_d_9_26 := capStep cap_l_8 (decHints cap_H 140 [0xfc4e52df21adf50f,0x7b50fa17b0c1ab0c,0x52dfab7b50f7b1ab,0xf1e10c7b50f7babf,0xf7d1df22b0c7d2a6,0x62df17b1fc118d1d,0xf50f17b7bfd1df80,0x7b7b50f2a6f11f9d,0xf7b50f31f250f31f,0xa6f7b0c32f1ad150,0x32f299df32f32f2b,0xdb7b7b50f832f50f,0xb1f9df50f7b50f0c,0xdb822df162df80c7,0x7b50f31f50f31f7b,0xfca1350df17b50f1,0xc31f5ad9ad2bd1ad,0xaa7d2bd0e1ad1adf,0xfa31f7b2bd11afc1,708913]) (by decide +kernel)
def cap_d_9_27 : List EntM := decD cap_WS 512 9 [0x5a011a006050201a,0x1a023800406050201a,0x30022080406050201a,0x27900406050201a,0x10022580406050201a,0xd3d80406050201a,0x27980406050201a,0x10023880406050201a,0xd1500406050201a,0x40f1300406050201a,0x21300406050201a,0x10021300406050201a,0x40f4980406050201a,0x24980406050201a,0x21a80406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_27 : LevelM cap_T cap_d_9_27 := capStep cap_l_8 (decHints cap_H 192 [0xbfc31faa7b5bbda3,0xdfa0c7b0c262df1a,0xbd28c30c732ff91,0x4711557242b6b2eb,0xb0b11ef362df4c07,0x1df7b20e1df8f0f6,0xd5bcc3d43dbd33ae,0xcceb030bd38c4453,0x4c035716a557336b,0x7b26b0b11ef462df,0xf1aa3d5b5babd332,0x1df00fa862dfaa1d,0x51df3b5b5c160fad,0xfeb04a1df0a6fe,0x6b00f4962dff02df,0xb10b5743dbb6b00f,0xdf06b6b00f45b315,0xf4c6b6ba62df9b1,0xb0bd0e2fcbd1dfa7,0xbd1df7242b6b7d2e,0x10bd117435152457,0x57f7fdfa6b7d2eb0,0xa41141]) (by decide +kernel)
def cap_d_9_28 : List EntM := decD cap_WS 512 9 [0x10021a80406050201a,0x22a80406050201a,0x10022a80406050201a,0x27a00406050201a,0x10021580406050201a,0x3c021580406050201a,0x10022380406050201a,0x43c0780406050201a,0x30020780406050201a,0x5c020780406050201a,0xa4020780406050201a,0x21e00406050201a,0x27a80406050201a,0x27b00406050201a,0x27b80406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_28 : LevelM cap_T cap_d_9_28 := capStep cap_l_8 (decHints cap_H 202 [0x7b1e1df6bb62df10,0xd2eb010a6f11a00f,0x10a40e157a6ba6b7,0xf7b2e1df6bc62df,0x6b7d2eb010bd11a0,0x154cf157a7f7fdfa,0xf6bd62dfab1df0a4,0x42f73c300f7b7e1d,0xb1df05ee1df9e1df,0xf7b8e1df6be62dfb,0xff62df1ba1df300,0xa00f160f2b577df0,0xdffc7fbca1df3d5b,0x1dffcfc70c1a2be1,0x7fbda1dfaee1dfce,0xf4ba2de1dffcac0f,0x2b2beb02b0bdf51d,0x77df43d00f4072df,0xd43d5b315ba0b575,0x5beb0a0bd3d1f6b3,0xa13d43d575ba6b7d,0xb0a0bd3d1fa3d43d,0xfa3d43da1577d2be,0xb93fcceb0a0bd393,0x5a1493f57f7fdfa6,10]) (by decide +kernel)
def cap_d_9_29 : List EntM := decD cap_WS 512 9 [0x360100406050201a,0x860100406050201a,0x460100406050201a,0xf80100406050201a,0x3f0100406050201a,0xf90100406050201a,0xfa0100406050201a,0x920100406050201a,0xfb0100406050201a,0xfc0100406050201a,0xfd0100406050201a,0xfe0100406050201a,0x180400406050201a,0x2e0400406050201a,0x3f0400406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_29 : LevelM cap_T cap_d_9_29 := capStep cap_l_8 (decHints cap_H 278 [0xbcceb07b0161df8c,0xf7b9b5788cc7b6b7,0x261df8c31a57b540,0x7b55789d2beb07b0,0x6b7b2eb0101131a5,0xd11a9bed1df5727b,0xbeb07b00cdb1515a,0x101357b5a9b57db2,0xe1a335736b7b2eb0,0x736b7b35beb03030,0xceb03038c313a335,0x35a1f6357336b7bc,0x6b7babeb0a0331a5,0xb0101aeba58c8c7a,0xd0e1a335736b7b2e,0x31a35732beb0303e,0x335736b7b2eb0101,0x6b7b5beb0a03151a,0xf8cfba54cfa57a7a,0x2b172df82b7b361d,0xb9b78750df7b6bfb,0xb6b76b7b7b3e1df7,0xb272df82b17b10cd,0xf7b17b8b77b6bdb2,0xb7b5bdb6b76b7b50,0xb6bdb5b572df85b7,0x6b16b7b17b9b7]) (by decide +kernel)
def cap_d_9_30 : List EntM := decD cap_WS 512 9 [0x5a0400406050201a,0xd0114006050201a,0x20080c0e870201a,0x20080c701c0201a,0x2008400e1c0201a,0x4620080c0e1c0201a,0x40f0080c0e1c0201a,0x2078040e1c0201a,0x401018400e380201a,0x40f0080c0e1d0201a,0x20080c0e1d0201a,0x207804061d0201a,0x1004061d0201a,0x207804062d0201a,0x1004062d0201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_30 : LevelM cap_T cap_d_9_30 := capStep cap_l_8 (decHints cap_H 264 [0x672df85b7b7b5b3b,0x36b7b6b1e7b6b5b4,0x16338b30abab3030,0x8b7cb76b461df503,0x2deadf8cc6f5b29c,0xf0f2fb5d2fbfb3e9,0xadf8c2fb21d5b2fb,0x2dfcb2b8b561dfde,0x540ffbcb5cb5fbd2,0x5b6c2f1dffbb2fcb,0xdf5c6c2fbfb1d29,0xc228c290ffb1d934,0x6cf340df7ddeadf4,0xdf22e22df2b340df,0xf2032dfd6ffc50f1,0xcf0ffb59f1dfbf1d,0x20f1df25d6cf5c4,0x5fb5d76b5d6b0e25,0xc2fb0e2fbfb9c252,0xea1df5b4c5b5b4cf,0x5bec6cf5b7d5b5b2,0x5b0f1df132df5b5d,0x24c24c5b4f1dffc2,0xdec24c2661df224c,0xdec5b25b5dec75d5,0xbfb5b25bfb232df5,0x5bfc25b3f1df5b2f,0xbfa1df5bec5b5bec,0x2b5d5bec6cf5b7d5,0x5d5b5d1f1df332df,0xc5b6f1dffc5b5b2b,0x1dfec5bec2bec2be,0xec2b5decfbec5b76,0xb2bfb432df2bec2b,0x5f1df5b5b2bfb2bf,0x5b70f5b]) (by decide +kernel)
def cap_d_9_31 : List EntM := decD cap_WS 512 9 [0x4012100c0e270201a,0x4670080c0e270201a,0x40f0080c0e270201a,0x20080c0e540201a,0x20080c0e940201a,0x20780c3e070201a,0x42b0080c20070201a,0x40f0080c20070201a,0x1a020080c20070201a,0x22020080c20070201a,0xd0080c20070201a,0xd0100420070201a,0x20080c62070201a,0x20096006070201a,0x20096406070201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_31 : LevelM cap_T cap_d_9_31 := capStep cap_l_8 (decHints cap_H 194 [0x732df903bdfb32df,0x32dfc32df3cc0f9c,0xd32df3c3d3dc0f28,0xffb5b9c932df96cf,0xb861df8c503dfcc0,0x5e32df0efb76bfb6,0xfbccfbcccc55b2cc,0x2df0efb76b2c6f50,0x3d22fb25255bcbf3,0x8b90f4cf47df2ad2,0xc5b90f042dfcb90f,0x202df452df0b90ff,0xf20b60f552df0bcb,0x652df0b01ffc3f1d,0x2df0bcc0b142dffb,0x6f31f01f2242df75,0x8b852dfcbcb5b5bb,0x1df01f40fcbcb40f,0x40f840f9cfbb6f96,0xf5001ffb40f9cfb,0x252dfcb8b2b6b5b2,0xb5b5b20b5b2cb5cb,0x6b7d8b7d250243fc,0x1d8b2952df2b6b8b,0xc25f58df2255d8b2,0xf8b93f5b5093f5b9,0xca52df2b6b8b6b93,0xb55b29c93fcc5ccc,10]) (by decide +kernel)
def cap_d_9_32 : List EntM := decD cap_WS 512 9 [0x2009a806070201a,0x20090806070201a,0x1a020089006070201a,0x110109006070201a,0x22580406070201a,0x23880406070201a,0x23100406070201a,0x23380406070201a,0x40f1500406070201a,0x21500406070201a,0x21a80406070201a,0x21580406070201a,0x180100406070201a,0x2e0100406070201a,0x360100406070201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_32 : LevelM cap_T cap_d_9_32 := capStep cap_l_8 (decHints cap_H 311 [0xb5b6b6cf5b7d2502,0x5b21d5b2b52df2b6,0xd1ffc5b9c252255d,0x6b03bdf5b93f5b50,0x2dfc52df5b2b6b5b,0xb55b29ccc5ccccd5,0xd0ce52df262df4ca,0xcbd4c1f9dfadfca,0xf2ad31fad8ad50f2,0xb504c0228cfcad31,0x2b10f5b6b0b11ef5,0x55d5b2f0f22362df,0xc0225b9c219df252,0xf2b6b0b11ef5b504,0xc2525bcb2522462d,0xb11ef5b504c0228,0xf22562df2b6b5b6b,0xb9cfc25255d5b2f0,0xb11ef5b504c0225,0x762df662df5b2b6b,0x53dad23d5bcb2522,0xf62df6cf0b1df23d,0x61df5bfc4f1df00f,0xdf9c2b6b00f50bda,0xb3d59cd6f9c3d072,0x4c0bd225b5b25b20,0xb6b5b6b6cf5b7d50,0x9c229c2522b62df2,0xb6b5b505b05b5bab,0xcb5fb2f1dfd62df2,0xb61df8c29c9c2cb,0xffb6b172df82bfb5,0xb5cb5ccccfb42b10,0x2df82b0c50225b2a,0xcb8f1df5222b6b27,0xfb0c61df8c2525b,0xbfb6b372df8fbfb5,0xfbcb5ccccfbcc2b6,0x5b2ab5cc540f]) (by decide +kernel)
def cap_d_9_33 : List EntM := decD cap_WS 512 9 [0x460100406070201a,0x3f0100406070201a,0x5a0100406070201a,0xd008a006100201a,0x20085406100201a,0x2008bc060e0201a,0x1002008bc060e0201a,0x2008a018030201a,0x20085418030201a,0x1e01004b0030201a,0x21580450030201a,0x20780450030201a,0xd0100450030201a,0x110100450030201a,0x1e01004b2030201a]
set_option maxHeartbeats 0 in
theorem cap_l_9_33 : LevelM cap_T cap_d_9_33 := capStep cap_l_8 (decHints cap_H 271 [0x72df80c0c504c022,0xbcb9f1df5222b6b4,0xb504c022525ad225,0xb522b6b572df85b5,0xb505b05b0e2abcbc,0xb6b5b6b672df85b5,0xb6ffc57f1df5bfb2,0xcb40fa72df4cb43b,0xb2b986f53c01fa1f,0x202df29c8b082dfc,0x61df20f59b9ccbcb,0x9bcbb72df9bcb9be,0x2df2cb772df8bcb,0x9bcf1df9b999b9b1,0xdcb1df85f9bdf1df,0x9def1df9872df9d9,0x49bf61df50e4b79f,0x46cb082df51f2b8b,0x462552b8bcb49bbb,0xcb071df53c2bcbbb,0xb2b9cb2bcb2bcb2b,0x4dffdf0e29cb2b2c,0x2df24451d244cf22,0x9202df53c64b6600,0x2bb4458b8b49b9b6,0x9492dffdf53c4266,0x4fc5002df42fc644,0xcb2f53c44b3bb2f4,0xe4b2fcc49750dfc,0x970f253c6264258b,0x2fca9df4bb5249b6,0xcca0bdf4b2f3b4bb,0x42f2cc42f442fb2f,0xcc42f5]) (by decide +kernel)
def cap_d_9_34 : List EntM := decD cap_WS 512 9 [0x18010048a030201a,0x20083006050901a,0x80100406070901a,0x20083006054401a,0x20083006051101a,0x80100406071101a,0x80100406070d81a,0x80100406072981a,0x20080c2c3e0281a,0x80100406570281a,0x20080c2cff0281a,0x80100406380281a,0x80100406970281a,0x20080c3e160281a,0x20085c06160281a]
set_option maxHeartbeats 0 in
theorem cap_l_9_34 : LevelM cap_T cap_d_9_34 := capStep cap_l_8 (decHints cap_H 293 [0x9d750df41d3b8c1d,0x40d1d1d51d1d4b2f,0xb171dfb4f8c4b0b4,0xdfb12df9b469b2b9,0x9b9b2b2b1d42b122,0x62df88271df8c9c0,0x4810f87172df0e83,0xb8302df88b879fb,0x9d462b49b371df4b,0xb0bcb8bed10f2b2b,0x2b2b49b471dfc6f4,0xe2b222dfc12df2b4,0xbdb08b402dff0f60,0x272df0e8952df88d,0xf1cf9c0888b87988,0x62df8a52df8860bd,0xf671df9c088b8794,0x99d89d871f10f810,0xf810f8b810f796b,0x1df20f4b8bfd9df1,0xb22dffb8b98b9777,0xffb42b998b468bfb,0x96b8871df08c602d,0x7bb742bdb6b7896b,0xdb3d5df4b1c889b8,0xb448bdbdb2c9db97,0xc6fdb32f62bfb99d,0xf99fb6b96bdbdb0,0x2dffbdbdb440e9f,0x6b1810c0c6f0edb7,0xbb742b94979986b9,0xdb4b8b32f8188b87,0x8b64842b8bdb97db,0x479ed3b41cd1fc5f,0xe4db6b474742b4]) (by decide +kernel)
def cap_d_9_35 : List EntM := decD cap_WS 512 9 [0x200ad406160281a,0x22080406160281a,0x28000406160281a,0x20780406160281a,0x80100406160281a,0xd0100406160281a,0x110100406160281a,0x20080c1c070281a,0x10020080c1c070281a,0x20083006070281a,0x10020780406070281a,0xd0400406070281a,0x110400406070281a,0x200830061f0281a,0xd0083006100281a]
set_option maxHeartbeats 0 in
theorem cap_l_9_35 : LevelM cap_T cap_d_9_35 := capStep cap_l_8 (decHints cap_H 290 [0xb4472bed3b41cd1f,0xdf61cbd60e4db442,0x1732f12b667960a1,0x1cbd663d43d48b67,0xf62b6672b63a1df6,0xc663b63d43d48b32,0x747d32df41b1df41,0x4902df4fb602df44,0x1df84b39f044fc64,0x40e97bb6b96b4bdb,0xb3b6db848b84bbdb,0xf48fb4dc1df44b4,0x4b4b64db1e49847c,0x742fbb8fb61d1df6,0x1f0bad4bb48b6986,0xb10f8b7b71df20f2,0x21f8b8b302df8b88,0xb702df40e8b21f8b,0xf8b88bd02df6b6b8,0x921f8b898eb1dfc7,0xb0b51f0bb9f86b8b,0xf2b751f2bc71df4,0xb2b51f2b51f2b2b1,0x802df2b7bb74b4f9,0x9806be02df8b2b46,0x2df8d02df4fb10f,0xe8d71dfab140df8f,0x8fb8fb41e85b85b0,0xe80edb86b86b888b,0xdb8dbdb1e8db8db0,0xb8b9b0d4b0b6b0e8,0x4522df0d9b42b9bc,0x3bb6f4b43af9b9b6,0x4cba1fa72df48b44,0x1f40f5b]) (by decide +kernel)
def cap_d_9_36 : List EntM := decD cap_WS 512 9 [0x200830060e0281a,0x100200830060e0281a,0x20085c060e0281a,0x10020085c060e0281a,0x8010042e0e0281a,0x20083112030281a,0x801004e6030281a,0x100602030281a,0x8010056c030281a,0x80085c9c030281a,0x20085c18030281a,0x2008a018030281a,0x20091418030281a,0x20085418030281a,0x22080418030281a]
set_option maxHeartbeats 0 in
theorem cap_l_9_36 : LevelM cap_T cap_d_9_36 := capStep cap_l_8 (decHints cap_H 254 [0x8b9be71df20f4b0b,0x2dfcb8b9bb72df9b,0xf2b4bcbc9b469b77,0xf9bcb112df9b012d,0xbc872df9dfb1dfe7,0xc5dff7f2b212df2b,0xb6b9b459f9bed3bb,0xf9bcbc0bdf4459f6,0x7f9b312df6b93bc9,0x9dbc5df2ba4fb4f6,0x9f412df2b2bbc59f,0x3d5df4b0b95fd7f5,0x72dfcb51f2b081df,0xccb40ecb49bcbcbd,0xe4fcbdb32f62bbcb,0x4cb5b46bed9dbdb0,0x10e2428e1f2f1edb,0xbb411441149bbb41,0x6bed9ed2bed0c011,0x15b1bb142bdb9b5b,0xbdf42b3b577dfb4f,0xfbb577df5b2b6ba8,0xb442b2bed3b40bb4,0x1df1e4b0e4cb6b42,0xbb468b51f8b49b18,0xbbb468b2b8b8b49b,0x8b4451f1d42b3b40,0xf4b0b51f2b0e48b4,0x10f2b2b51f2b281d,0x2b9b8b51f2b51f2b,0x12df9812df4512df,0x1a1df60bbd62b467,0x2f12b5b49b62b2b6,0x63d43d611bb3]) (by decide +kernel)
def cap_d_9_37 : List EntM := decD cap_WS 512 9 [0x22d80418030281a,0x21580418030281a,0x20780418030281a,0x28100418030281a,0x100418030281a,0x80100418030281a,0x1e0100418030281a,0xd0100418030281a,0x110100418030281a,0x680418030281a,0x1002008802e030281a,0x2380042e030281a,0xd040042e030281a,0x11040042e030281a,0x1004f0030281a]
set_option maxHeartbeats 0 in
theorem cap_l_9_37 : LevelM cap_T cap_d_9_37 := capStep cap_l_8 (decHints cap_H 311 [0xf62a1df60ba6f68c,0x6cb5b49bf0f62b51,0x1df64b0e646612df,0x49b9b62be72df65a,0xb663bbb446cbcb5b,0x42bf72df42b1df40,0xcb464012df4502df,0x60bbd644fc4bc4cb,0x5b49b62b2b64b1df,0xe4b63d43d32f62b,0x9bbb46381df0e4b4,0xbb462b082df2b2b4,0x6cb622df0e49b49b,0xdf2b4b2cf0bb4bb4,0xf6b2b2b92b94b0c1,0x22df4bbdb49bf12d,0xdf581df4b6912df0,0x402df51f44b4b9cb,0xdf49b322df42f4bb,0x12df422df2bcb88b,0x1df44b4b43bb4f6a,0x2b322df4182df4ec,0xcbf12df0e4112df4,0x1df64b4b640d5b44,0x62b422df282df62d,0x4bb6cb022df49b5b,0x4bcb49b4b8bc29df,0xfc1df3b4b781df3b,0x382df812df8b49b4,0xbcb49b49b48b5b8b,0xb912dfdb045b4cb5,0xb1d1f299df822df6,0xd11412b4ed42bbd3,0xab40f6b5b577df43,0xbdf312df0e43b3b,0x6b622dff12df45bc,0xdf5bdbb4f6b46b44,0xb45b412dfdb5b1c1,0xb822df5bcb022dfd,0x6881df0e4b40e4b6,0x8bbbbb461e949bb4,0xb46db922df0e48b4,47947]) (by decide +kernel)
def cap_d_9_38 : List EntM := decD cap_WS 512 9 [0x80100406070e01a,0x80100406071c01a,0x20080c0e161381a,0x80100406071381a,0x400406071381a,0x100406070b01a,0x80100406070b01a,0xf00802030b01a,0x801004061f0381a,0x20083006100381a,0x80100406100381a,0x1004060e0381a,0x801004060e0381a,0x100418030381a,0x80100448030381a]
set_option maxHeartbeats 0 in
theorem cap_l_9_38 : LevelM cap_T cap_d_9_38 := capStep cap_l_8 (decHints cap_H 360 [0xb981dfdeadf8c9c0,0x2df8fb9c562dfdbf,0x1d998b22dffb8b37,0xb8bfbfbe22df99fb,0xdbc6fdb0fbc22dff,0x72df8dbdbb52df0e,0xfb1e9f0f99fb8db4,0x1df9c1c0edbf22df,0xdbb32df9c5cadfa8,0x3dc0f2e9fbc32df,0xf9cfb9c1cb81df9c,0x9c1e9662dfdbc52d,0x99c1cfbdb532dffb,0x1cdbc81df1c9c1c9,0xdf732df9c2b2c1df,0x9762df832dfdbd52,0x2b632df932dfdb3e,0x1c9c1c992b1c2bdb,0xb22dffb9c1cdb49f,0xfdb4e96b992bdb2b,0xf2b0fbdbfb9cd32d,0xb2b3c1df2b1ce81d,0x32dffb5e92bdb2bf,0x4b40e4b2bdbfb2ba,0x4bde5dfbb46f81df,0xe9bbc0f46db4fb4b,0x2fbb449c0f0e4db0,0xdf81edb91edb0694,0xb5bdb042df8db572,0x91df9c0bd5fdbdb8,0x1ecb082dfcb2bcb0,0x9c09c9ccb8b452df,0x99c99c4c1df191df,0x2dfd62dfdb9c9cfb,0xf0b242df8b40f814,0xc5df77f0b77f0b21,0x77f0b77f291df0b7,0xb772df21fb22df8b,0x1ff22df21fc22df8,0x542df8b21f532df2,0x42df8b6b6bbcbc8b,0x2df742df8be42df6,0x42df342df052dfd4,0x1df20f9c0ccf34f9,0x7f5c1df6c1df0b39,0x32dffb9872df9fb7,0xe62dfdb21fa32df6,0x2dff42df6b6bbc9c,0xdf8842df152df8b4,0xa5fa42df442dfc42,0xb2b0b9c0b2b0b48f,0x22dfcb9c0b9c3cf0,0x2df082df2b72b2bd,0xcb2bbccb2b9c2b03,0x52df652dfcb552df,0x2df9c6b2bcb2bcb8,0xdb9dbdbbddbdb075,0xdfe52dffcb62df1e,0xad8db342]) (by decide +kernel)
def cap_d_9_39 : List EntM := decD cap_WS 512 9 [0x80100440030381a,0x11c002030381a,0x80103c02030381a,0xd0400802030381a,0x230400802030381a,0x110400802030381a,0x390400802030381a,0x682002030381a,0x882002030381a,0x20085418030801a,0x1004500c0181a,0x10042a0c0181a]
set_option maxHeartbeats 0 in
theorem cap_l_9_39 : LevelM cap_T cap_d_9_39 := capStep cap_l_8 (decHints cap_H 308 [0x71fdba6fdbdb0db0,0x62dfc62df1edb9db,0xbdbdb442dff52df0,0xdf8db162df8db6b6,0x276e24c2bd4e2687,0xdf9c2b0c0c0e23d2,0xdf5c6b2b9c2e2262,0xc03b1df0940df591,0x2dffbe22df7c1df9,0x2df932df9232df13,0x642df5bdb042dfd3,0xdf5bfce42dff42df,0x2df672df85b9c062,0x1df8962dfa62df86,0xbfb8fb808088ab69,0x742df40f8142df9f,0xb8db8e52df052df8,0xb80808791df86b86,0xf8db88842df890e2,0xb8fb808088db891d,0xf942df8242df9fbf,0xdf86b8ad8db8252d,0xb80808c1df8db991,0x8352dfa42df890e2,0x140dfab687df8db8,0xfab5ba91dfab5bab,0xbfb80d1dfab89c1d,0x8e32dffb8fb5bfb5,0xdfd42dfb42df5b5b,0x2df85b8f52df8152,0x5b0edb86b6d6b867,0xac1dfdbdbb91dfdb,0xb0edbfb83d1dfdb8,0xdf5bdb8f32dffb8f,0xdfdb672df85b8c42,0x91df9ccb86b88162,0x9ccbcb8be72dfcbc,0x46d91df2e4b44b9c,0x2df0e49b49b49bbb,0x46cb082df51f8ba7,0xb9ccbbb4bb468bbb,0xfe41df2b060df2bc,0xb772dfcb0e9ce91d,0x72dfcb2b972dfcb2,0xbcb382df182dfcbf,0xb9c2bc72df92bcb2,0x282df9c2]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_9 : List EntM := (((((cap_d_9_0 ++ cap_d_9_1) ++ (cap_d_9_2 ++ (cap_d_9_3 ++ cap_d_9_4))) ++ ((cap_d_9_5 ++ cap_d_9_6) ++ (cap_d_9_7 ++ (cap_d_9_8 ++ cap_d_9_9)))) ++ (((cap_d_9_10 ++ cap_d_9_11) ++ (cap_d_9_12 ++ (cap_d_9_13 ++ cap_d_9_14))) ++ ((cap_d_9_15 ++ cap_d_9_16) ++ (cap_d_9_17 ++ (cap_d_9_18 ++ cap_d_9_19))))) ++ ((((cap_d_9_20 ++ cap_d_9_21) ++ (cap_d_9_22 ++ (cap_d_9_23 ++ cap_d_9_24))) ++ ((cap_d_9_25 ++ cap_d_9_26) ++ (cap_d_9_27 ++ (cap_d_9_28 ++ cap_d_9_29)))) ++ (((cap_d_9_30 ++ cap_d_9_31) ++ (cap_d_9_32 ++ (cap_d_9_33 ++ cap_d_9_34))) ++ ((cap_d_9_35 ++ cap_d_9_36) ++ (cap_d_9_37 ++ (cap_d_9_38 ++ cap_d_9_39))))))
set_option maxRecDepth 16384 in
theorem cap_l_9 : LevelM cap_T cap_d_9 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_9_0 cap_l_9_1) (LevelM_append cap_l_9_2 (LevelM_append cap_l_9_3 cap_l_9_4))) (LevelM_append (LevelM_append cap_l_9_5 cap_l_9_6) (LevelM_append cap_l_9_7 (LevelM_append cap_l_9_8 cap_l_9_9)))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_10 cap_l_9_11) (LevelM_append cap_l_9_12 (LevelM_append cap_l_9_13 cap_l_9_14))) (LevelM_append (LevelM_append cap_l_9_15 cap_l_9_16) (LevelM_append cap_l_9_17 (LevelM_append cap_l_9_18 cap_l_9_19))))) (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_9_20 cap_l_9_21) (LevelM_append cap_l_9_22 (LevelM_append cap_l_9_23 cap_l_9_24))) (LevelM_append (LevelM_append cap_l_9_25 cap_l_9_26) (LevelM_append cap_l_9_27 (LevelM_append cap_l_9_28 cap_l_9_29)))) (LevelM_append (LevelM_append (LevelM_append cap_l_9_30 cap_l_9_31) (LevelM_append cap_l_9_32 (LevelM_append cap_l_9_33 cap_l_9_34))) (LevelM_append (LevelM_append cap_l_9_35 cap_l_9_36) (LevelM_append cap_l_9_37 (LevelM_append cap_l_9_38 cap_l_9_39))))))
def cap_d_10_0 : List EntM := decD cap_WS 512 10 [0x4010187c0a04030b1,0x20080c0a04030b1,0x20080c0a0404829,0x20080c0a0403029,0x1004060502029,0x20080c0a0403101,0x401018400a0403172,0x40f0080c0a0403172,0x1a020080c0a0403172,0x22020080c0a0403172,0x1e01004060403172,0x401018142404030ea,0x401018143604030ea,0x401018400a04030ea,0x40f0080c0a04030ea]
set_option maxHeartbeats 0 in
theorem cap_l_10_0 : LevelM cap_T cap_d_10_0 := capStep cap_l_9 (decHints cap_H 584 [0x39b0c0e10e209fe1,0x22113220e10ccb11,0x10c1e139b125f0e1,0x105ff4f1c1ff1f12,0x20c211e3f1212121,0x62f0c0c172f0c33f,0x3f82f1212f21213f,0xebeb3e023f1c3ff,0x7f0e0bcf0e028f6e,0xf1297f21287f6e0e,0xe0eb8cf1acfa9f55,0xeb0eb00ec21efeb4,0xeeb00eeb00eeb00e,0xf212a7f6e0ebeb00,0x9f124f89f75f1265,0x9cfeb043f004f009,0xc7f0e9f034fb7f00,0xb9f0af85ff9ff7f0,0xfd9fd7f08fc9f18f,0xbeb2e0eb95f79f67,0x5eeb0e0ccfa5f00e,0xebcb5dfebbd21ef,0x13c48f6e0eb0ebeb,0xaf38f58f13cecf3c,0x54b57470b0bdcf12,0xf6d2f0be6f4e6f0b,0xbcfbdf4bcfbdf4d2,0xf01efeb00c5df4b4,0xb7cf0b0b0f01ef0,0x2d2d54b57ea0df4b,0xe1a1214b8b2c14b,0xc5df21215a57171b,0x7cf30f2eb0100e10,0x7a3f72d2d5c7cf5c,0xf8a8ab884b4d1125,0xb5a57877b4d2f3d2,0xabeb080ab0c5df84,0x52d2d782d2d87cf8,0x11b0e13121814b8b,0x10c5df215357172,0x722d2d87cf82eb01,0x7577cd1188b2d2d5,0x522e50e7d2f0e757,0x594b229210dfeb2e,0xd552252d584b220e,0xb7eb9beb7702b9b2,0x89bf51df2c9b2959,0x9b58b2deb9beb06c,0x1f6c6c06c6cf1bdf,0xbd0f9b568f4b4c1b,0x7702b948f9b9b4c8,0xf68b257581df4b8b,0x4bc71df4b8b4e71d,0xcb5df454beb4beb0,0xb1f3c78f4b1c043c,0x4b54c1f6f8bf6f4b,0x8b0e0becf8b3be1f,0xdf60b0beb4beb040,0xb4b3a1df4b0b4ca1,0xcb5df44beb4beb04,0xb0bc5f4b0b00b40b,0x9b3b44f19b3c4b54,0xb0e1215c138f0b4b,0x8e01efa14c5c3b11,0x5c00e5c1eb01011,0x150b0df3b8b24c5c,0x58f13b4b4d3b3b1]) (by decide +kernel)
def cap_d_10_1 : List EntM := decD cap_WS 512 10 [0x1a020080c0a04030ea,0x22020080c0a04030ea,0x2078040a04030ea,0x40101814240403026,0x40101814360403026,0x401018400a0403026,0x40f0080c0a0403026,0x1a020080c0a0403026,0x22020080c0a0403026,0x20080c0a1202026,0x20080c0a2202026,0x20080c0a1b02026,0x20080cf20502026,0x20080c0e0502026,0x20080c3e0502026]
set_option maxHeartbeats 0 in
theorem cap_l_10_1 : LevelM cap_T cap_d_10_1 := capStep cap_l_9 (decHints cap_H 633 [0x22df3ababcc8abab,0x1bdfa4bc2fab7b45,0xbb1fabeb0ab04abf,0x4b9b3b58bf6fab0a,0xe1217c12afab3b1,0x4c7c1b310107b11b,0x4ceb01011cb5df31,0x3b9b158b7c07cb1f,0xc8e130f1dcf1cd11,0x25c0e1eb4e14c115,0x15c5cb1f0e5c115c,0x3b3b1123b2b5f4c1,0x2d381dfac27702b2,0x26c82b51df252d7,0x6c22d22deb2eb02c,0x126c026ca37df252,0x7f22d0f255af4b1b,0x7681df4b27702b2a,0x23cd71df4b24425,0xdf6523c22eb2eb06,0x4b26af4b1c026a37,0xb65f2e1f251b13b,0xc1df4b0b04080f0e,0xb4a1df4b0b440be,0xbeb4beb0604b0b4b,0xb4b6a37df64b4b0,0xb124b54be5f4b0b0,0x1215c189f0b4b3b1,0x1130e121213b1a0e,0x221eb3eb010249df,0x54af1b21b01b030f,0xabab75f11b4b4d11,0xaab0ab07b4aabcc8,0xb3abc2f0eabc12df,0xb0ab03baba37df34,0x3b5acab0ababeb3e,0x1217c124fab1b14b,0x1ef113121217b13,0x7c2eb3eb010210e,0xf1cd111bcaf1521b,0x22d298fac026c299,0x76fac02c16f2f5f2,0x6c2c206f6c46f22c,0xfacac2c1b2c1226f,0x2ac2d0fa8f22af0d,0xf2c256f54f2c222c,0x5e1eb100e1f9f87,0xc0c110c0c0e20c1,0xbf0df0e1ee0df0e1,0xf110e271f1212ac2,0x61c20af0e1eafb8,0x92f3b63b0e2aaf3b,0x2ca01dfacdafac06,0xc666f6623b1c84f2,0x22c1b6160f0df3ba,0x63b662e1f74f2262,0xe04f11ef018f97f6,0x5115200fe08c7df1,0xf21b5eb1258af252,0x8f021baffd21259a,0x1df4e01c5dfee02,0x584f2250e2546f2b,0xf21b512255d0df22,0xad0df9d0df0e25fa,0x2e1eb102e1b7f022,0xc5b1135b0c1010e2,0xdf0e122113220e10,0x88f1130d153f1df0,0xe3f108f1]) (by decide +kernel)
def cap_d_10_2 : List EntM := decD cap_WS 512 10 [0x20080c200502026,0x200934060502026,0x20085c060502026,0x200914060502026,0x200890060502026,0x220804060502026,0x22d804060502026,0x207804060502026,0x3001004060502026,0x801004060502026,0x1e01004060502026,0xd01004060502026,0x1101004060502026,0x1004060702026,0x22080406050213e]
set_option maxHeartbeats 0 in
theorem cap_l_10_2 : LevelM cap_T cap_d_10_2 := capStep cap_l_9 (decHints cap_H 604 [0xbbe0df3b06fd0e0b,0x9d0df0be8f3b63b0,0xfde0dfc8f06401df,0x60b3b0bd01dfc01d,0x801df20bfac694f6,0xf66b8f3b54f901df,0xf3bf3b60d1b616d8,0x1ef0d9fa9f664e0d,0xf3e08e01ef3e00f0,0xac5c0df3f5f6e030,0x3b31123b31232d2d,0xf3ae0df3b1b3eb13,0xa0fae0bcf031ef0d,0xc36f306fe01df6e0,0x333b338d3b30c23a,0xb7bf3ce0df3b1b31,0x25023250e2e9f033,0xd3b32250235b251e,0x3325252d0fa8f228,0x25fe0df21b51333b,0xe1eb104e185f232,0xc6110c1013b0c0e2,0xdf0e1261120e1220,0xf0df113b64d114f0,0xdb7dfde079f1cd1,0x1261b3ac1b3132c0,0x30c1b31361b30c33,0x213152d121c7f01b,0xb501b01b3135b252,0x315671f121528d61,0xf1b31361b5dd0df3,0x215c1b9f21b52f0d,0xf5c6bf25c3b1311,0xdf61b301b01b3133,0xaf1bac1b3132c5f0,0x4d136153f1261b37,0x7f55f1b33f0df1b3,0x216fbe08cedf6e0d,0xb122ac3b292f3b21,0xb5e0df3b3be8f3b3,0xbdceb1dc11ef0df3,0xfb01df01fe0e7f01,0x6f3e0e01df00f01d,0xc64f8d66f8d0c8d2,0xdf94f5f0df0c28da,0xdf7e0df001df6f0,0xf0df0c7bf7f0df6e,0x1b9f0df10c101df8,0x522502e251e2f7f0,0x225028d8d228d8d2,0xf22e1f74f2250e25,0xe258e0df2cf0dfd8,0xbaf0eabc9f21b511,0xf30d5f0ab3bab3ab,0xab5bfad0dfabef0d,0x1df6f0dfab3ab3,0xb3eaf356f7bf30ab,0xb3323aca2fcf0df3,0xb31333b4e0df3bf3,0xc131217c167facf1,0xf63137c701df22cd,0xc1b301b101df8f0d,0x8f11b3ac1b263132,0xf111b39e0df33638,0xfce095f8cfcd1f0d,0x2301df0e2f8ff01d,0x1df25bf401df6bf2,0xf7e0b0f6e034f070,0x30c1b3132b00db7d,0x1361b30c3314c61b,0x47f01b30c1b3]) (by decide +kernel)
def cap_d_10_3 : List EntM := decD cap_WS 512 10 [0x100406050213e,0x10040605021f2,0x40f0080c0a040306a,0x20780406050206a,0x100406050206a,0x40101814240403176,0x40f0080c0a0403176,0x1a020080c0a0403176,0x22020080c0a0403176,0x1004060502052,0x801004060502052,0x1a020080c0a04030a6,0x10040605020a6,0xd010040605020a6,0x22020080c0a04030ca]
set_option maxHeartbeats 0 in
theorem cap_l_10_3 : LevelM cap_T cap_d_10_3 := capStep cap_l_9 (decHints cap_H 460 [0x11df8e0b0f0eb4e0,0x1b13c111df1b13c0,0x4f01b1311df211df,0x1598e0d2f0eb4e01,0x511df411df1b1595,0xa0e1215c145f01b1,0xe14c15c13b11b0e1,0x5c3b11ba11b0e1a0,0x1df1b4c1b01b030f,0x37f11b3b4d111b81,0x11b11b1a114c15c1,0x1a30f5c0cf4c5c3b,0x2c09f41ba01b01b3,0x11df1ba11df1b31a,0xa41d11df14c41bab,0x27f1baf11df434d1,0x911dfae0eb4e035f,0xf1b13cc11df1b13c,0xb957f01b1abfe11d,0x9b572cf83f6c7702,0xc2deb06c2c2c51df,0x16c6c0326df856c6,0xc14cd0f45421df46,0xba10101b0e1a1215,0x326df41eb0103e11,0x21df44c404030f5c,0xa4cc4ab0e44d1153,0x326df44bab4ab34,0x44583f40ababeb04,0xdfbb3e131217c141,0xc2607c4ceb0108ce,0xdf02fe0cd1140d54,0x13c621df3c13c521,0xdf1e21dfbbfc21df,0x631df8bfce0031,0xb89d89d83e0531df,0x1df0c3c7b721df87,0x21df4bf7b921dfd2,0xf7b0cf21df7bfbfb,0xab131df7b10c331d,0xab7b43abaabcc8ab,0xb7b43abaabc2f8ab,0xc83fab0ababc2fa4,0x1df02fe03b14b3b3,0xf13ca31df3c13c93,0x1df1141dfd31dfeb,0xfabaabcbf8abab34,0xbaab29ffb87b43d5,0xdfa0ab541df7b43a,0xca9bf87b438a8241,0x34f31dfe31df4a33,0x131217c1441dfa13,0xb0e1314c17c17b0e,0x1b4c1b07c4c1b317,0xcd111ba41df]) (by decide +kernel)
def cap_d_10_4 : List EntM := decD cap_WS 512 10 [0x10040605020ca,0x11010040605020ca,0x20780406053901a,0x4010187c0a120201a,0x401018400a120201a,0x4010b80c0a120201a,0x4011200c0a120201a,0x4410080c0a120201a,0x40f0080c0a120201a,0x10020080c0a120201a,0x1a020080c0a120201a,0x22020080c0a120201a,0x20080c0e120201a,0x20091406120201a,0x4010b80c0a8e0201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_4 : LevelM cap_T cap_d_10_4 := capStep cap_l_9 (decHints cap_H 575 [0x13cb41df9e0eb4e0,0x41df1b13cc41df1b,0x14c17c11b1151dfe,0x351df4c87b111b13,0x1b251df7b63137c,0x3dbf1b7b631381b3,0x11b3f41df336311b,0x5cdc0e5ccd051df1,0x1b01b1b31b1ba5c,0x5c41f41f5c3b41ba,0x2c41f41f431ba30f,0x1df1b551df1b31ba,0xb751df370f41ba65,0x1ba851df434d4a41,0x72b22cb9b2522d21,0xb991df39b1939b71,0xdbdf329357891df9,0xb0b13f29b29b822f,0xbcb0b54f9b59b2d4,0x479b162df9b2b9bc,0xa1df9b469b99b9b7,0xf48b99b577a1df1,0x50df089b9b2c28bd,0xf6b06f56cb1f2d2,0x47df9b99a0f9a0fa,0xdfa9ad1df432b2bf,0x18cb2b22b9a57298,0x2270f0cb0f2522d2,0xaf1df2350df7172b,0xdf454adf1b54adf1,0x51df2257d0f428e1,0xd824d2bfdf2bfdfe,0xdf2b6cb0f2c2d20c,0x1db7df20e96b5011,0x9f1df61b32b72b73,0x2b9b572b72bd0f32,0x6c2c2c4c2d21870f,0xfc81df5c5911df2c,0x12b92c9340df161d,0x7a3fd0fa2e02df43,0xf4d2bfdf29b57a3f,0x6c26f2d4b098d51d,0x962df896b5521df8,0x1df80e92b262df99,0x8787122df7b8bbbf,0x8578d0f99612df7b,0xd4b88288951df89b,0xfb85931df86c56f2,0xdbdfa87b438898fb,0x218289b2bfdf578f,0xfb85b41df86c2c2d,0x387877bbb31898fb,0xf89b57878d0f321b,0x550e759cd828a51d,0xb756c546f256c52d,0xf0e921e971c5df76,0xf0e7642df0e7262d,0x595061df2959e42d,0x759fb2fbcb161df2,0x52d5018df5d0f9b7,0xad0f9b977545a8f2,0xf1e79432959298df,0xf4d0fafdbdf3062d,0x45261df3fdbdfad0,0xf2b6cb1f2d9d0345,0xe9a0f9a0fa0f6b36,0x9a9a9d432b6b92b0,0x8cb2bcb2b]) (by decide +kernel)
def cap_d_10_5 : List EntM := decD cap_WS 512 10 [0x401018400a220201a,0x4010b80c0a220201a,0x40f0080c0a220201a,0x10020080c0a220201a,0x1a020080c0a220201a,0x22020080c0a220201a,0x20080c0e220201a,0x22d80406220201a,0x1e0100406220201a,0x40f0080c0a130201a,0x20780406130201a,0x100406130201a,0x4010187c0a1b0201a,0x4010b80c0a1b0201a,0x4410080c0a1b0201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_5 : LevelM cap_T cap_d_10_5 := capStep cap_l_9 (decHints cap_H 588 [0xdf0bb8f51c4f4b0b,0x2df8b2b9861dfe81,0x9bed1df8b8b74746,0xdf8b4698df4698df,0xb8b28b578a1df2a1,0x88b1b1a61df71f68,0x96b0c51b1fc4f0c0,0xb72b7a2b2b0e9a0f,0x72bbd1df45e1dfa2,0x1df1b1971f39572b,0x20c153e1c4f11856,0xdf1a11b91b94d30f,0x71b771f11ba3ff02,0xb091b661df4d1125,0xdf896b51810cc4f4,0x80e92b562df99c62,0x7222df7b8bbfd1df,0x71f998812df7b878,0x81b181888b829579,0xbfb85181eafc4f4b,0xdfa87877b4a8898f,0x8b5787871f388022,0xc151e1c4f111b18,0x7b1311b981611ef2,0xb1b357282cdf11b8,0xf0e50e752cd111b8,0x1e976b75252252c4,0x42df0e7562df9922,0x5761df2f42df0e70,0xfb861df0e2521b52,0xf171f15172d75122,0x51c4f515016df571,0xbd37df171f139977,0x37df11e7961b51b1,0xf1365961df371f1d,0x7521b51b82cdf171,0x77c4f0e52522520e,0x52df7725299220e9,0x1df28a61df220e7a,0x2fa3f211b50e25b6,0xa11df1b4c1b1b4c2,0x61dfa3f191df5c1b,0xf1b551df1b5d30ff,0xbaa3f012df431aa3,0xb8b871df41ba1b31,0xa3f22f3b1b86f4d1,0x1b31b1bab5f3b22f,0xbab11df1b811df1b,0x32dfe61dfa3f3b41,0x1b5d1b31ba30f5b1,0x3f671df41ba651df,0x71df3771df431baa,0x1ba1cf434d4a41b1,0xf22f0b0df7722f5d,0x722f321df1b7af4a,0xb5d371df5d232df7,0x1b071df3e739f5d1,0xb471dfa71df271df,0x2df8b70f8b252211,0xd1df38b7172b22d6,0xdf38b1f6f3f6f9bd,0xf26484e1f2257a91,0x96b3b53cb1f3b012,0x7a0e499a0fe62df4,0xf4957347e1dfa474,0xf63cb0f6200e42e1,0x99072df696b5111d,0xb367673136db7df6,0xf411f48be1f62571,1553]) (by decide +kernel)
def cap_d_10_6 : List EntM := decD cap_WS 512 10 [0x40f0080c0a1b0201a,0x10020080c0a1b0201a,0x1a020080c0a1b0201a,0x22020080c0a1b0201a,0x20080c0e1b0201a,0x1e01004061b0201a,0x10020080c0a530201a,0x1a020080c0a560201a,0x22020080c0ab30201a,0x20080c38050201a,0x20080cae050201a,0x20080c70050201a,0x20080d2e050201a,0x20080c4e050201a,0x20080c2c050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_6 : LevelM cap_T cap_d_10_6 := capStep cap_l_9 (decHints cap_H 666 [0x45c11df43c663b21,0xfa4f272df4291df,0x1ba474731a449493,0xb444d64e1f425747,0xf84b93bdf66f4b04,0x9372dfbb96b5621d,0x1dfbb4bb94662df9,0x3bdfbb9ef1dfbb2e,0x4b462848b897b57d,0xfb45a31df44b4b3b,0x834a4498fb472df4,0xb2621420e457e1f4,0xdfbbfbbb5c41df64,0xbb2313bb698fb572,0x9cd4bb48b57828df,0xc584f253c0e50e75,0xe91a2df7976b753,0x42df0e7662df0e92,0x9595259742df0e71,0xe754bfb2fb9ca4f2,0xdf5e1f4574f254b0,0x493a2df797755026,0x959d3bdfbbe1f462,0x8df4420e7f52df77,0xdfbbe1f459e1f482,0xf81c64f4b0952828,0x99372df896b8721d,0x9d89d80e92b762df,0xf888b897b97b6bbb,0xf883fa2f2d4b8870,0x38a88fb8fbfb889b,0x8b181dfa87b8a7b4,0x4c1bc4f218081df8,0xbfb8fbfb81bdbf1b,0x31b7b387bbb31381,0x2d559cd81b1b8b1b,0x202bdf59beb509b5,0x6b9b95956c55d0df,0x6b579b0e92999b79,0x61df2d0f9559b6b9,0xb9b1b981df125957,0xdfa81df2512dffbb,0x9fb2fb881df9bb81,0xdf6ceb2b06c72d79,0x7fb6c70f76f6ce50,0x96b0e7962df5e90e,0x1cb6b0e92e79776b,0xb612df2bbbcb1b2b,0x1fb70ffbcbc81dfc,0x51151eb501c4f0e5,0x110e9716b1252251,0x6b16b571b62df0e9,0x5271f15515061df2,0x12df0e14e1df0e12,0x4f7722e1fb49f117,0xe72110c121eb201c,0xe7c62df0e9111e90,0xc0c97792e76b96b0,0xb0c6b9115e1df2b0,0xe81df0c1812df2bb,0xbeb5040e54b0c1fb,0x598fadf545faf254,0xb462497bb7bb6b49,0x2596bbb6b574bb9b,0x1df4bb4e1fbb5545,0xb11f1e421bbb146e,0xeb4b01c774b4b99b,0x74bbb4bdaf1c4b1c,0x62df0e91a2df790e,0xdf9bbbb072df0e9e,0xb93e76b96b0e7372,0x1fb7e1df2b781dff,0xdf70f6b9bbbb1b2b,0xfbbbfbbb291]) (by decide +kernel)
def cap_d_10_7 : List EntM := decD cap_WS 512 10 [0x401018400e050201a,0x40f0080c0e050201a,0x1a020080c0e050201a,0x22020080c0e050201a,0x20080e06050201a,0x401018403e050201a,0x4010b80c3e050201a,0x40f0080c3e050201a,0x10020080c3e050201a,0x7e020080c3e050201a,0x1a020080c3e050201a,0x22020080c3e050201a,0x20780c3e050201a,0x2078043e050201a,0x20080e08050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_7 : LevelM cap_T cap_d_10_7 := capStep cap_l_9 (decHints cap_H 592 [0x9d0df504b0b80f0b,0xd6f2b6b1c5df8b0b,0xf57cb7d6f8b872df,0x80f861df80fcb580,0x580f5bb480f80f9c,0x4649f4881df9b80f,0xfb591df791df280f,0xdf25c504c01e2122,0x1f6b30f41f30f1c5,0x2161df972df2b6b4,0x2a4f5257f61df70e,0xf231ab81dfa81df2,0xe245a5091dff81d,0xf4babccabfbd6f4d,0xc5df8ab50fb0ad0d,0xb6d6ba72df86d6d1,0x7ccfbccfbccfb2b6,0x7b43fbafb5cc57fb,0x91df5a5391dffbcc,0x504c022122fb2fb5,0x2df8fbfb1c5df27c,0xb72fb0e2fb2b6bb7,0xfb22bb313fb5257f,0xd22fb691df5353cf,0xb10e24e1eb102e1c,0x41149b582df10c16,0x1bb41142915171bb,0xe6f214b0b11444d1,0xdf9bcb9bcb0bcb0d,0xb29b29b8b9bcbc72,0xd347c1df9b31419,0x64b91df39b1ba1df,0x331b1f30f3f9b0d3,0x32b0d3cb36bcba0f,0x31cb3a3438b56cdf,0x2e153f3e172f33cb,0x3130c3cb3135b312,0x36313071df323132,0xc4b0db82f130d31,0x6b4a2dfdb0c210c1,0xccbdb0d682df0c2b,0x22df7b5bbb28b980,0x1dfe12df7b310c13,0xf0c315b39b5b0cc9,0x2313cb5b3124e162,0xb25f1e10e3130e13,0xcb5b3ab5b313133a,0xedf3a3438bf6f383,0x8f1e1c3f3310d3fd,0x3313cb5b33121e18,0xf1133fdedf133132,0x2f11212123f17cad,0x1ad11df1287dfa12,0xedf9b31832df28b2,0x91df4a751dfcbafd,0x1df8b548dfa9b31c,0xfdedfa434d124a17,0xe22e1287df7e1a4,0x1b1b1fdedf1130f1,0x1b1b548df1e10c63,0xcb31bfdedf1e1263,0xf39beb309b0c8b0c,0xc0c8b0c0c30c0ce6,0xccb0c39b0c36b9b0,0x8b39b5379b0ccb30,0x3bb9b6b31370f8b3,0xc30c39b1b33a12df,5616]) (by decide +kernel)
def cap_d_10_8 : List EntM := decD cap_WS 512 10 [0x20080cdc050201a,0x4010600c20050201a,0x4010b80c20050201a,0x4011400c20050201a,0x4012280c20050201a,0x4410080c20050201a,0x45b0080c20050201a,0x42b0080c20050201a,0x40f0080c20050201a,0x10020080c20050201a,0x3c020080c20050201a,0x1a020080c20050201a,0x22020080c20050201a,0xd0080c20050201a,0xd0100420050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_8 : LevelM cap_T cap_d_10_8 := capStep cap_l_9 (decHints cap_H 572 [0x259beb509b52d559,0x6b9b95953c5dd0df,0x9b5579b993239b93,0xb7313595961df255,0xf9b1b33b12df3bb9,0xe4bbb4b4b323e91d,0x5a2dfd6fcb8bc8f0,0xbbbb46cb49bbb4bb,0xcb80f8b852dfbb9d,0xb49b3d1dfbb552df,0xb0b3b0bb46cbbbc,0x2df42b6bcba0f3b4,0xb698df9490e40b88,0x4cb14bdf4acb3448,0xbf4b4b5bb4b4b0e,0x982dfbb9dbb80f8b,0x68b49bbb4bb80f0b,0xb8b49b1e1dfbbbb4,0xb40be6f54bb468bb,0x8dfa82df49d480f3,0x4d0f48b545740b69,0x8b54cdf4a698df34,0x11df60bb0f6200e4,0xbc82df62b6bbc62,0x43168b9626db7df6,0x411f6349b1b36bb6,0xf60bd2f6512d611f,0x82df69d680f6411d,0x1f68b56576bc60bd,0x1df69b556bb64317,0x64b664bbb64634e9,0x1dfbb932df6711df,0xdfbb60be82dfbb3d,0xbb468bb52dfbb1e1,0x21bb44bb349b9bbb,0x2df4e11df40b663b,0xff82df44d1df4a3,0xfc52df4244bc40b6,0x14d4271df48b698d,0x444dfcedf4a6434d,0xf921df4b94f4b04b,0x6b6a2dfd6fbc4bbb,0xb4bbbc4292dfbb2b,0x2dfbb80f8b9bb9b,0x49b14bdfbb5a1dfa,0x5bb4b6f91df6a1df,0xb80f4b4bcfbdfd8f,0xbbbbdf392dfbb9db,0xba61df45bb5780f0,0xdfb02dfbb828df4b,0x1df49b54cdfbb9a1,0x3b44b4b460a1dfaa,0x32df4d31df44b4b4,0x4fb492df45d1df4b,0x2df4cc440b5a1df4,0xd3448b9a1df448d5,0xf64b4b62140d3440,0xd1dfbbc32df6e41d,0x60b6a1df592dfbb6,0xbaa1dfe52dfbb2bb,0xb49bfcedfbb33168,0x44b8b4bcb7cadf4b,0x33bf3b00bdfa9b4b,0xf591df8bae31df3b,0x72df7d1dfcb4d32d,0xcb14bdfa9b692dfd,0xfa9b452df8b4acb3,0xdfa334a8b38b54cd,0xdf4bbb41e4ba3fce,0xdf4b00bdfbb464e0,0xbbb4e32dffb84f31,0x44fb14bdfbb46fbb,0x4854cdfbb468bbbb,0x40dfcedfbb4bb4]) (by decide +kernel)
def cap_d_10_9 : List EntM := decD cap_WS 512 10 [0x20080c1c050201a,0x10020080c1c050201a,0x20080c88050201a,0x20080c62050201a,0x22020080c62050201a,0x200c1406050201a,0x20093406050201a,0x200a5406050201a,0x4010b9cc06050201a,0x2009cc06050201a,0x200ad806050201a,0x4010b93806050201a,0x20093806050201a,0x20083006050201a,0x4011205c06050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_9 : LevelM cap_T cap_d_10_9 := capStep cap_l_9 (decHints cap_H 731 [0xbeb96f00b96f0e0b,0x6f6e0df0be6f96f0,0x72dfbcbc0b96f0b9,0xdfbccb6b0b7a2df6,0xdfbccb0b192dfe72,0x79bbc0bbcbc0b082,0x951df9b9652df58b,0xb50df8bb50df8b8b,0xbcbb9b1b1b1df19b,0x1df2b1df9b6b6bbc,0xdf9b1df3b1df9bab,0x3f5b1dffa1dfcb1,0x7e0dfe6f4b0bc17f,0xfbc96ffbfb21df0b,0x2df2b6b8a2df772d,0xdf182df2b292dff7,0x752df98bc0bbc282,0xc02df0cb50df8b89,0x1dfbb1df6b6bbcbb,0x7b4b1dfeb1df7b7b,0xf0b1df8b1dfdb1df,0x52d559d3f07f6b1d,0xe0df253c9beb509b,0x9b996b9b95953c58,0x59b995579b0e9299,0x12595b61df2d0f95,0x3c1dfbb9b1b1c1df,0xf4c1df9b2c1df227,0x60dfcb5c1df26c1d,0x9beb309b160df8b1,0xf0d39e0dfcafe6f3,0xf32df691df8b160d,0x1df39b9d1df36b9b,0x379b8c1dfcb3cbac,0xdf8b38b3a51df9b5,0x2df3bb9b1b3139c1,0xdbc1df39b1b3391,0x1df3e6f31b3f52f3,0xb337c5b3f41df3a4,0xe3bb3138b8383cb5,0x770002f3cd0d31b2,0xe6f00772e0eb3e0,0xeb772d2d773e06b0,0x6f4ae6f153e72d2d,0xef03155bb0e515ae,0x3e08e01ef3e00f01,0xf3e06b0030f7e0eb,0xa2d2d7361dfab51d,0x1baeb1a4a1124315,0x1ef031c12dfabb4,0xeb3e0f1bdf3e00f,0xdf3e06b0002bdf6e,0xc4315a7461dfac51,0xaeb41ba11abb4a13,0xba0f33130b1f316d,0x3cb32b0d336b3cbc,0x3cb0d1df3a34a6b3,0xf22e1eb104e1f2f3,0x10c16b130ccb22a0,0x7132482df0ccb0c1,0x1df116b0e1221151,0xe1d12df0e13cbfc,0xb30131212a0f1e4f,0xb0c2a0f2b2110c1e,0x682df2bcb31130cc,0xc322b315372b32b,0xbcb6b3113cb316b3,0xb3b0b1f31e12df3b,0xbcba0f8fadf3b40,0xdf42b882df42b6b4,0x4bbbdf4cb9494782,0xf2d1df4a4cb34a6b,0xf4bebbb0442e4b11,0xf0b8fadfbb46ce0d,0xbbbcbb6b440bbcd6,0xbbbbcbb460b192df,0x6561df9bb5bb744c,0xcb6b4bb4bbbdfbb4,0xf41bbb141d1df0e4,0x4b0b4b4bbc0bbb11,0xdf0beb4b00b4b0b,0xbc2bbc0b4bbb4bde,0x2bbc0b9a2df872df,0xc82df2bbc0b882df,0xb9d2b292df2bbbbb,0xb9d2b9952df52b72,0x1dfcb6b2bbccb9db,0xcb7d1df5d1dfbb4d,0xfbb6b2bbbbb1b2b1,0xf3b3b041b1f6d1d,0xdf42b6b40c0ca0fb,0x4da4944350df4892,0x411f41312df4a114,0xcd43411f]) (by decide +kernel)
def cap_d_10_10 : List EntM := decD cap_WS 512 10 [0x40f0085c06050201a,0x4980085c06050201a,0x1a020085c06050201a,0x46020085c06050201a,0x22020085c06050201a,0x200a5806050201a,0x20096006050201a,0x2009e806050201a,0x20096406050201a,0x40f0091406050201a,0x1a020091406050201a,0x22020091406050201a,0x4350089006050201a,0x40f0089006050201a,0x10020089006050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_10 : LevelM cap_T cap_d_10_10 := capStep cap_l_9 (decHints cap_H 600 [0xc5ba0fa0a033a15c,0x3f4a6ba6bf47dfa5,0xf1a3aa371dfa2baa,0xa41baa6ba6bafc1d,0xa0b0f3a5cb1fa44d,0x2ba2b4a5c2ba0fa0,0xa40d1df3aab71dfa,0x3aabb1fa11f411f,0xf5bdfaab6da0fa0a,0xa8a6ba6b992df46d,0xdf4aa314bdf4aa2b,0xfa36daa6ba6ba1d1,0xb2ba0fa0a03aabb1,0xd1df4aa3a2ba84a2,0xa0f3030331b1fa32,0x6ba92df0d5b37c5b,0x31aac1df0e32b383,0x431b3a8d1df0e3bb,0x511eb501510e51cd,0x9911916b13925251,0x5255155715261df2,0x138bcd1df1170e12,0x721d4f0e1f12df0e,0x1ee0df1eba01a117,0xba30f8b042df7721,0xd1df4315e1dfa6b8,0x1a52df8e7d0f0e7f,0xb41ba11a698df4a1,0x4b0e54b31022dfab,0x9545fe0df2eb5045,0x92dfbb9bb6b44995,0x29bb557459bb462b,0x74bb4828dfbb5545,0x41bbb140e1df0e42,0x8baf6f8b774b3bbb,0x74b430f0df3beba0,0x6b8baf6f8b142df7,0x72e1df435b7e1dfa,0xabb4af6f3f52df8e,0xa12346dabb41ba13,0xa9a5c30f253ca233,0xdf3a457a7d0fa2a9,0xacd1df1a698df548,0xbf6fa44da45a57a7,0xabf6fcc53ca3c3aa,0x7a74fdbdfa8a95ba,0xf4aa354cdf4af6f5,0x331a35a57a7a0e1d,0xf32395b37c253c32,0xdf0e3bb31a3572d0,0xb0f1e1cd435353e1,0xfdf40c0c130f21e1,0x4d1144d1e142212b,0x4d14d0e144cd414d,0x40c4d10c130f22e1,0xdf4254adf4d2140c,0x4b44cd40e1a14471,0xb0c210c1b0f0c4b0,0xdb2b6b46b4aa2dfd,0xdfbb2350df9bb4bb,0x4fa1df9e1df4d602,0x1b1cdbb0c]) (by decide +kernel)
def cap_d_10_11 : List EntM := decD cap_WS 512 10 [0x1a020089006050201a,0x22020089006050201a,0x110089006050201a,0x110109006050201a,0x20088006050201a,0x10020088006050201a,0x20099806050201a,0x2009a006050201a,0x1a02009a006050201a,0x28300406050201a,0x22800406050201a,0x28380406050201a,0x28400406050201a,0x23800406050201a,0x1a022080406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_11 : LevelM cap_T cap_d_10_11 := capStep cap_l_9 (decHints cap_H 642 [0x141426dfb0f3b4b4,0xe1df8f1df4442df4,0xa44350df4cc440c9,0xe14d4d41cd43444d,0x1b10c124e11f0df1,0x2bb1b1211b0c0cbb,0x6e140d3bb41311b2,0xe20e142adf1cd1cd,0xd13e9df10c1135b0,0xe9df1cd0e13231bc,0x3cd17cadf0e131b3,0xdfbbcd0e14121213,0x28b0f1b051df142a,0xe9df4bb140c542df,0xd4bb1481b0ccdbb3,0xdf4411b83e9dfbbc,0x104e14d40dcd47ca,0xc0e211d2f0e1eb10,0x20e0c110c16b10c0,0x2df0e1220e151712,0xdff91dfde1df1170,0x1df0e16b6b1e1ae1,0xc4b00c0db3e9dffe,0x2dfdb0c210c1d2f0,0xb2b6bdb6b792dfba,0xc270f8980c0c2bd,0xfce1dfee1df802df,0xb6b0cbbbe1df0b1d,0xdf7b0c1f1df7b0c6,0x11eb501510e510f1,0x916b19925251b0f5,0x52551557152990e1,0xa1df4d11902df0e1,0xf1df1170e13f1df0,0xb0f0e1eb10104e14,0x110c16b135b0e211,0xe122115171320c5b,0x30d5f1df11502df0,0xb6f1df11912df0e1,0x5b3131b0f33d5f3a,0x3081df3835b5b3ab,0x7f1dfa0e340d3aa3,0xd2f0cb7df2e07700,0xd2f1e07700eb2e0,0x2f2e71e06b0e78df,0x151b1d2f11e7eb7d,0x55151b1d2f13655,0xb9e0eb4e0249df6e,0x51711b0e132c1e06,0x1361b1eb11b0e126,0x1ef6e01b0e11b0e,0xc1e06b8e0eb3e00e,0xb112bb51711b1132,0xb1eb1e13bb1b0e11,0x4b0f1b0c4b42e4b1,0xe0c426dfbb4ebbb0,0xbb40cbb6b41b0c41,0x45bb741b0c470f0c,0x12df4bb440cbb11f,0xbbb46bbb14411f42,0x1b0f10c121212111,0xf20c22b21eb200c0,0xb11892df2b0cca2d,0x272b2122b2bbbbb2,0x312df2b0e0c12bb5,0xc16b2b118f1dfbb,0xabb0f36b2bbbbb0c,0x3ab6d30303311df3,0x332b3836b6ddb7df,0x1ba30c0e343163a]) (by decide +kernel)
def cap_d_10_12 : List EntM := decD cap_WS 512 10 [0x22580406050201a,0x23d80406050201a,0x23880406050201a,0x1a022d80406050201a,0x40f1500406050201a,0x21500406050201a,0x21a80406050201a,0x21580406050201a,0x10020780406050201a,0x3c020780406050201a,0x1a020780406050201a,0x24c00406050201a,0x1090100406050201a,0x6f0100406050201a,0x300100406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_12 : LevelM cap_T cap_d_10_12 := capStep cap_l_9 (decHints cap_H 716 [0xb31b1b34c72d724c,0xdf7726eb301b01b1,0xb33e11ef1b35b642,0xbf1df61b36b1b6b1,0x3991df36e771f2e7,0xb354adf1b361b393,0xf254b0e54b1b3bb1,0x1f4eb504b0f52f0d,0x9bb6b41b24995951,0x5455745259bb11f4,0xdf44412df4bb4425,0x24c1bbb47bb14cf1,0xb01b1b31b1b34c77,0xb742df772bbeb301,0x36b1b33e11ef1b35,0x1df38e7ef1dfbb1b,0xb3bb1b3d91df33a9,0x2f32d1b3bbbb3bbb,0xc53c313511df3abd,0x71f38395b36d3abc,0x3cf1df433163a357,0x1b1b3b5a5df1df0e,0xa42df4f11df43b21,0x1df400fd02df430f,0x41cf486f2411f485,0xa34d34d4d1aa41b4,0xb3f0df4b42e4b1b4,0xfbb4ebbb04b0f1,0xb00f400fb42dfd6f,0xb11f4112dfbb6b41,0x741b661df4d51dfb,0x2df4bb440dbb45bb,0x41bbb14ff1df4450,0xf0df1a1121211bbb,0xeba0611df01b0f14,0xa30f5bc42df25b21,0x2df4312dfa6b5b31,0xf31a2bfdfe51df60,0xabb4a11245a7c61d,0xb5b6dabb4311ba11,0x1b31b1b344f4b2c4,0xf2c4bbbeb301b01b,0xb31b35bd42df791d,0x32ca02dfbb1b36b1,0x3b02dfbb5371b31b,0xb1b37c1df33b91df,0x3b1b3bbbb3bbbb3b,0x9f0850df5f0df5c,0xf2c21dfd21df14b0,0x430fda2df972df41,0x845c2b6b41f6b41f,0x1df2a3f939f671df,0xbb1df2b1df5b0cc9,0xee1df15b4daab1df,0x22df7b5bbb3de1df,0x102df202df002df4,0x22153c4c2e21b7ba,0x5c9d970f210df30f,0xe1f4257871df7242,0x34d4d14da2c1df22,0xa402df2302df7bbb,0xfa1aabfaab333b55,0x5ba6daab30f5baeb,0xaa71dfa82bfdfa5c,0xedf4afdedf3aaa3f,0xdf4aa5f1dfa14dfc,0xc1baa502df0eaff1,0x31b1bab1f5cdc0e5,0xc3b4eba01b01bb0f,0x431ba30f5c41f2b5,0x5a71b71b31ba2b2b,0xfbb11f434a4a39d4,0x77eb8e077001ba11,0x5e7006b0e7cdf4e0,0x57bcfbdf4b2177eb,0x152426df155da1df,0xeb3e0326df9e055,0xdf4b3c13c8006b8e,0xf4b3b157b787bc71,0xf16d7beb3b7b3a1d,0xf9e01b7b117b426d,0x6b8e0eb3e08ced,0x52782d71df4b2128,0xdf3b7b4a1df4b3b1,0xb17b11c12df7bea1,112574]) (by decide +kernel)
def cap_d_10_13 : List EntM := decD cap_WS 512 10 [0x1a080100406050201a,0x46080100406050201a,0x22080100406050201a,0x72080100406050201a,0x180100406050201a,0x2e0100406050201a,0x1a1e0100406050201a,0x221e0100406050201a,0x3f0100406050201a,0x460d0100406050201a,0x1680d0100406050201a,0x220d0100406050201a,0xb40d0100406050201a,0x230100406050201a,0x390100406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_13 : LevelM cap_T cap_d_10_13 := capStep cap_l_9 (decHints cap_H 600 [0xf7bab7bab6f0df3b,0xf86d4b07b04be21d,0x7b6b6d4ab6d4ea2d,0x1df7b87b87b87b6b,0x7b3b1df14bdfbb5a,0x1df7b9e1dfacb1df,0xa7b6b7b6b7b0c3ae,0x1df7bab7f0df3b6d,0x2df82b4b07b07bf2,0x7b7b87b842b6d4fa,0xdf7bdb1df7b4b1df,0xc8f0dffb7b0c3be1,0x7b02031df7b17b7,0x7cfb0d0b2df8fb4b,0x87b6b7b6b8a7dfbb,0xdf7b6a1df7b8287b,0xdbb0c7b8c1df35b1,0x6b7b6b3fe1df7b1c,0x7b7c9f0dffb1b37b,0x82b4b07b07b131df,0x87b862bfb2b1b2df,0xbdc1df36b1df7b7b,0xdffb0f1df7b0c7b7,0xff50df68f72d7f50,0x21dff50dfaf0df5a,0xf77eb7b0731df7b4,0x1dffbad1dffbe42d,0xb6bfb122df7bfb9f,0x7e7062df77612df7,0xf1a1dfe02df891df,0x6d7b93c1df7b7a1d,0xb7b12f1df7b8e1df,0xe1bf0df12177211,0xf0cf42df77eb2012,0x222df7b0c0c1bd1d,0xf18e7812df7b6b0c,0x7b8a1df2a1dff02d,0x22df7bfb1df0c1df,0xf0df81b7b117b110,0x7bcc53c7b3c4babc,0xf48847b210df7bab,0xdfbb9a1df577b7e1,0xa6c1df7b4c1df54c,0x5a577b77b233f1df,0x7c7b253c7b2210e2,0x8dfbb0e27b210df2,0xc1dfaa1df577b782,0xe9dfbb27b9c1df35,0x53577b734f1df213,0x1211df0df1312121,0x52df28eb30831df0,0xb322df7b5b3135b2,0x8283138e12df36b5,0xdf33ba1df0d31537,0xb31b3113116d37c1,0x741dfaaba241dfaa,0x4aa8a86daab7b6da,0xdfaab53ca3c3a3a3,0xfa8aaba97bcca941,0x1df313a3a34a181d,0x7b5b3151df3ab334,0xedfbb338383ab37c,0x31cd43abc1df33fc,0xb3a912df0e36f1df,0xdfaaba441dfa3b31,0x6daaba5b7b5ba451,0x34d4aa281dfa8a8a,0xaab9d82bab7f1dfa,0x41df0ab7b437bfab,0x3abaab6d2b8eba08,0xa35a787b438a87b4,0xdc82b7c1ba1334a4,0x1b01b7b631b1b37c,0xb1b37ce2f2b8eb30,0x71b7b631b387b631,0xb1b3cc1df3363353,49]) (by decide +kernel)
def cap_d_10_14 : List EntM := decD cap_WS 512 10 [0x5a0100406050201a,0xd0400406050201a,0x110400406050201a,0x114006050201a,0x20080c0e1c0201a,0x20080c0e380201a,0x20080c0e270201a,0x20080c3e070201a,0x20080c20070201a,0x20089006070201a,0x20780406070201a,0xd0100406070201a,0x110100406070201a,0x2008a006100201a,0x100450030201a]
set_option maxHeartbeats 0 in
theorem cap_l_10_14 : LevelM cap_T cap_d_10_14 := capStep cap_l_9 (decHints cap_H 684 [0x431b1ba3bdc8dc3b,0xdffb8eba01b01b7b,0x22df7b431ba5b352,0x1ba81ba6b1b6b1b4,0xa4a35a71b71b7b43,0x750df8ab6dab34d4,0xfab5b001dfab5bab,0x6d87b541dfab7b4b,0x6dab2b2dfa72df6d,0xd6bab6d6dab992df,0xb7b87b85b85b87b6,0x1df9b1df7b1df5b5,0xf7b5b7bce1df7beb,0x7c7b6b6d6b7b422d,0xf7c5b7c70f87ce2f,0xc7b331df7c5b101d,0xdfe2ffb87b251df7,0x92df5b7c3b2dfb72,0xbe2f6b7c5be2f7ca,0xb5b7b87b85b85b87,0x22df7b5b7b8b1df5,0x7b3e9df1f1df10c4,0x2fe07b6be2f6b7b,0xce71df1b13cf51df,0xb1522dfca1df1b13,0xf56c52d0e506c591,0x96b956c5f8f202bd,0x22c92df0e923e96b,0x22dfcb842df922df,0xf2d0f955052dffb6,0x2dfa22df2595722d,0x52fb2fb822dfcbb2,0x25252252c4f1e502,0xd92df0e9221e926b,0x152df0e2242df0e2,0x25271f20e5722df2,0x3c590e2fbc22df0e,0x3c5301df253c1e50,0xe92df996b98fadf5,0x92df1e920e91a2df,0x2df622df9c0a2dff,0xdf432df22342df33,0xdf2e1f90e5259942,0x2e2fb11f2fb9c532,0xb0ccb0c26b5e2520,0x50e24a2df0ccb22c,0xb2832df2252df6e2,0x80f0e0b33f0e25bc,0x1df0b9c0b59c00b,0xfbccb6b0b9c0b9c4,0xbcbbc0b9a2df5a2d,0xdfcb6a2dfbc0bbc0,0xfcb9552df580f622,0xc80fc22df80f822d,0x42df932df2cb80f9,0x2dfb32dfa32dfcbd,0xe2c32df9ce32dfd3,0xe0c22b0f0e25204,0x9c22ca2df20c26b2,0x1f1e252e2aa2df0c,0xf9c4d22c42df1e21,0x25ccd542df22442d,0x50df26bf225c5c0e,0xf5c25c5200cf05c0,0xc5b25b4bfdf41f30,0xf5c41f5b6b41f6b5,0x22dfa22dfda2df41,0xdfe22dfd22df0e2b,0x2532df52032dff22,0xd25ba32df2832df2,0xf5bb42dfa42df5b4,0xab5babcc0eab352d,0x29f0abfbab5b5bf,0xdab6dab6d6dab55b,0xbab2b2dfea2df6d6,0xcfbccfb6d6d6b6d6,0xb5cc632dffbccfbc,0x2dfd32dfb32df5b5,0xdf5b25b5b442dfe3,0x1df224c0e24c352,0x520351df04c24c27,0x2ffb7c5b25be2f7c,0xb6b7c3b2df0b2dfe,0xdffb2fb0e2fbe2f5,0xb5bc32df5b252732,0xf22352df5bf32df5,0x5bbbb44b4bcd542d,0xbb46801df0e4b44b,0xb2dfbb852dfbbbb4,0xcb552df80f8b49b5,0x9bb52dfbbbb4bb46,0x468bbb452df449b4,0x1df20e53c59bb4bb,0x9bb92950e95bb590,0x2d52dfbbc52df259,0xe52dfbb5bb5]) (by decide +kernel)
def cap_d_10_15 : List EntM := decD cap_WS 512 10 [0x100406160281a,0x80100406070281a,0x20083006100281a,0x100418030281a,0x8010042e030281a,0x400802030381a]
set_option maxHeartbeats 0 in
theorem cap_l_10_15 : LevelM cap_T cap_d_10_15 := capStep cap_l_9 (decHints cap_H 251 [0xf6af4b78f4bfcf77,0xa2df774bbb4ba01d,0xdf862df3a2df3e71,0xfbb172dfa62dff62,0xbb272dfd62df372d,0x9900572dfbb472df,0xbb01df0b30df0900,0xe9262df988bf080d,0xe9662df0e9562df0,0xf3e91c5df762df70,0x72df799bb0e9b62d,0xdf8d6f972dfdb973,0xdb8672df772dfa72,0xbb44b4b8dbb72df8,0xc01df0e4b44b4bbb,0xbb982dfbbbb4bb46,0x2dfd6f8b49b5b2df,0x2dfbbbb4bb468b4b,0xbbd72df449b49be8,0x4bea0dfbb4bb46cb,0x1dfe5f4b3af4bc5f,0x2df162df4bbb4bd0,0xb2dfb82df362dfa8,0x2dfbbd82df462df6,0x72df882dfe72df39,0x2df492dfbbf82dfc,0xdfbb092df382df69,0xbdf090592dfbb292,0xb00de01df04004f5,0x942b42b2b531df03,0xe40d9a0f2b9492b,0xf082df182df992df,0xdf44482df0d4282d,0x2df882df2b4bb782,0xa92df0d44192df29,0xb30df0902b792df,0xb30df0b30dff01df,0xc92dfb30df631df0,0xa2dff92df9d92df9,0x2df91a2df2a2df90,0xa2df6a2dfda2df4a,0x7a2df8a2df2b2dfe,0xf0b2dfaa2dffa2df,0x1b2dfba2df3b2d]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_10 : List EntM := ((((cap_d_10_0 ++ cap_d_10_1) ++ (cap_d_10_2 ++ cap_d_10_3)) ++ ((cap_d_10_4 ++ cap_d_10_5) ++ (cap_d_10_6 ++ cap_d_10_7))) ++ (((cap_d_10_8 ++ cap_d_10_9) ++ (cap_d_10_10 ++ cap_d_10_11)) ++ ((cap_d_10_12 ++ cap_d_10_13) ++ (cap_d_10_14 ++ cap_d_10_15))))
set_option maxRecDepth 16384 in
theorem cap_l_10 : LevelM cap_T cap_d_10 := (LevelM_append (LevelM_append (LevelM_append (LevelM_append cap_l_10_0 cap_l_10_1) (LevelM_append cap_l_10_2 cap_l_10_3)) (LevelM_append (LevelM_append cap_l_10_4 cap_l_10_5) (LevelM_append cap_l_10_6 cap_l_10_7))) (LevelM_append (LevelM_append (LevelM_append cap_l_10_8 cap_l_10_9) (LevelM_append cap_l_10_10 cap_l_10_11)) (LevelM_append (LevelM_append cap_l_10_12 cap_l_10_13) (LevelM_append cap_l_10_14 cap_l_10_15))))
def cap_d_11_0 : List EntM := decD cap_WS 512 11 [0x20080c0a0403172,0x20080c0a04030ea,0x20080c0a0403026,0x1004060502026,0x20080c0a0403176,0x20080c0a120201a,0x20080c0a220201a,0x20080c0a1b0201a,0x20080c0e050201a,0x20080c3e050201a,0x20080c20050201a,0x20085c06050201a,0x20091406050201a,0x20089006050201a,0x22080406050201a]
set_option maxHeartbeats 0 in
theorem cap_l_11_0 : LevelM cap_T cap_d_11_0 := capStep cap_l_10 (decHints cap_H 688 [0x7ee0df0e7076b7cf,0x86df011dfe86df0e,0x254df2eeb0cf0e7e,0xcf077cf0eeb00eeb,0x956df707cf07cf07,0x3f107f77956df0e7,0xe06b003f102f52fb,0x31df111df1e09070,0x4df6eeb321df0e07,0xf2e0eb0ebeb0ebe4,0xf3c13c17f1e03f9d,0x3f15f12f05f13cd3,0x70e06b0f4f013f1e,0x1df0e0fe0df0e090,0xb00eeb00eeb0eb42,0xebeb0ebcc5df2ee,0x62f1272f212f3f6e,0xe0f2f0c3f125f82f,0x27f0a9f057f043f0,0xf55f09cf045f065f,0xcf04f87f33f47f23,0x14f8cf35f97f37fa,0x70e06b0e4fd4fa7f,0x1df0e00f0df0e090,0xb0ebeb01eeb0eb21,0x3c18f6e05b4df1ee,0xb7fbb28f13cbb3c1,0x7eb0e7d50df908f1,0x3fd50df17f7956df,0x50df18fd50df23ff,0x7f938f7736f76b7d,0x11df0e7ccf934f96,0xdf58f77921df0e76,0xfc9fa5ff7f2e7166,0x7eb0e721ecf95f48,0x721133f121294df7,0xa0df968f77eaf76b,0xdf0e70b0df90c1e,0xdf78f2e7fbf0e7ef,0xfdcffcf1c5f77164,0x77eb0e74b944f1b5,0xbbb4b04f72f4bd3f,0x77341df766f76b74,0x54fbb6af95af916f,0x811df0e7001df0e7,0x5fcaf174df26f3e7,0x76b6b06fbbf5fbbe,0x527f050eb500950,0xdf4e6b354df0e6b5,0x79568f79538f7441,0x8f2955c0df99516f,0x92f84f2957af995b,0xeb101212164f274f,0x19bf20c21137f121,0xc198f0c3f0df0c6b,0x212f7f9271aaf0c0,0xd21dfbafa2f12caf,0xd0df8afdaffaf9af,0xf4bbcc1ff1f76f15,0x4b15feb4b0bb4b52,0x2fbc4bbb4b35f82f,0x6f0df53f6bbbcbf9,0xfbc88fbc29f541df,0x9dd0df7bb3bfbb0b,0xc8fc9f241df141df,0xfbb4e0dfbb94fdcf,0xe8f8afd11dfd8fa2,0xb8e0df7e0df5e0df,0x9df0906b6b6e0dfb,0xeb250df00250df3f,0xb250df0250df45f0,0xf741df6e6b1e7df6,0xf9ea0df9972af967,0xdf88f8f0df98f95a,0xdf2f0df1f0dfaf0,0xf5f0df4f0dfabf9f,0xf0df7f0df4bfbf0d,0x7f2eb50553c5759c,0x92956b1e95753c54,0x5757166df58f770e,0xdf2f8fc8f101df29,0x1df2957bf995df0,0x14f1eb1012121213,0xd31df20c21c06df1,0x11df0c6b17f0df0c,0x271295f5bfbb0c14,0xf401dfa2f12bb219,0xfbb3d7df6bf1c11d,0xdf901df801df701d,0xf0906b6b3f7dfa01,0xc06df1b9cf0450d,0x50df0eb1b75f89f0,0x4f6b6bf46df5e6b4,0x96af91b70c1b0c93,0xabf1b9d0df0c1b0c,0xdf0c1b0c511df0bf,0x331df1b311]) (by decide +kernel)
def cap_d_11_1 : List EntM := decD cap_WS 512 11 [0x22d80406050201a,0x20780406050201a,0x80100406050201a,0x1e0100406050201a,0xd0100406050201a,0x110100406050201a,0x100406070201a]
set_option maxHeartbeats 0 in
theorem cap_l_11_1 : LevelM cap_T cap_d_11_1 := capStep cap_l_10 (decHints cap_H 346 [0x87f253c5956df759,0xceb524f905e86df5,0x6b96b91b20e95753,0x164df78f77570e95,0x94f95ad0df91b257,0x95711df91b2911df,0x830dfb3f830df41f,0x7f62f830df12f05f,0xff9f099f830df1b9,0x1f830df28feb1b0a,0xcedf41fe31df84f4,0x6b41f1b41f8f0df6,0x1df41fabf1b6be7f,0xf1bfcf101dfa5fe1,0xfe5f91b4afd5f73a,0xe8fdaffaf9aff11d,0x1df1b3d7df6bf09f,0xe6b8bf1bb11dfa1,0x50df55f0650df090,0xfd9fbcf00650df06,0xf441df0e6beb650d,0xe6b741df6b6b841d,0xf954f90b0df9ccf3,0x3bfe11dfaaf99756,0xfae0df531df521df,0xf5bf4bf621df9e0d,0xdfc01df631df721d,0x7f759331dfbbfb01,0x50553c5acf253c50,0x7956b1e920e957eb,0x74df26f775c5f795,0x21df4e0dff11df21,0x2c21df295be0df9b,0xf02fc2f6d95d01df,0x2f8cf25fc2fe3fc2,0x5f79f0e9fc2fb7fc,0xf31df74f6debc2f8,0x6d511df6daf0df6d,0xdf6b6d531df521df,0xfb5ff8f48f4bfe21,0x746fb21dff5f911d,0xdf09f5d0df9f21df,0x1df8e0df7e0df5e0,0x1dff01df031df70,0x30dfe2f8bf131dfe,0x30df13f930df03f9,0x30df08f1ba7fc3f9,0xfeb1bb9fd7f0c7f9,0xcf0dfe2febf64fe2,0x1df721dfe2f1be2f,0xcf331df1b6be2f63,0xdf06f1b44f301dfe,0xf1b76f91b7a8fc21,0xdfde0df031df6e0d,0x1df801df8bf1bce0,0x6b6b3f7dfa01df90,0x40df65f0540df090,0x841df4e6b540df05,0x31df9931df9831df,0x1dfcbfe31df9bf9a,0xebfd31dff3]) (by decide +kernel)
set_option maxRecDepth 16384 in
def cap_d_11 : List EntM := (cap_d_11_0 ++ cap_d_11_1)
set_option maxRecDepth 16384 in
theorem cap_l_11 : LevelM cap_T cap_d_11 := (LevelM_append cap_l_11_0 cap_l_11_1)
def cap_d_12 : List EntM := [([0, 1, 2, 3, 4, 5].map xN, 10, 2)]
set_option maxHeartbeats 0 in
theorem cap_l_12 : LevelM cap_T cap_d_12 := capStep cap_l_11 (decHints cap_H 32 [0x4febc1febf1feb6b,0x2f6bebe4febf2fd,0xf6b05f6b17f6b62f,0x3fe3f52fd3ff4f12,0x72f07f13f03ff3fb,0x82f15f]) (by decide +kernel)
theorem cap_root : LevelM cap_T [([0, 1, 2, 3, 4, 5].map xN, 10, 2)] := cap_l_12

def T_raw : Nat := 6196109759511015424
def wit : Circuit := ⟨[⟨.or, [1,5]⟩, ⟨.and, [4,0]⟩, ⟨.or, [4,3]⟩, ⟨.and, [6,3]⟩, ⟨.or, [2,1]⟩, ⟨.not, [7]⟩, ⟨.and, [11,4]⟩, ⟨.and, [10,8]⟩, ⟨.and, [11,5]⟩, ⟨.or, [14,13]⟩, ⟨.not, [9]⟩, ⟨.or, [16,12]⟩, ⟨.and, [17,15]⟩], 18⟩
theorem wit_legal : PEqualNP.MetaComplexity.FanInTwo wit := by simp [PEqualNP.MetaComplexity.FanInTwo, wit]
set_option maxHeartbeats 0 in
theorem wit_ok : ∀ x : Fin 6 → Bool, wit.eval (List.ofFn x) = fOf T_raw x := witOK_sound wit_legal (by decide +kernel)
theorem upper : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) 13 := ⟨wit, wit_legal, by decide, wit_ok⟩
theorem lower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 (fOf T_raw) t) : 13 ≤ t := by
  by_contra! hlt; exact lowerSplit (T := T_raw) (Tp := stop_T) (V := 13) (Lf := 10) (p0 := 12) (p1 := 14) (p2 := 30) (p3 := 31) (by decide +kernel) (by decide +kernel) stop_B (by change LowN true stop_R stop_T 10; exact stop_L) (by decide) cap_root h hlt

end PEqualNP.Outside.V_meta_128675__k13_aux

theorem PEqualNP.Outside.V_meta_128675__k13 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196109759511015424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6196109759511015424 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_128675__k13_aux.upper, PEqualNP.Outside.V_meta_128675__k13_aux.lower⟩
