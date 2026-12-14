import Rule30.CompassQueueFilterTrace
import Rule30.CenterMasks
import Rule30.Plan.Packed

/-!
One lane per deterministic three-state transition table. Each of six
edges either enters one of three states or emits the alarm. A window
survives in a lane if some starting state remains live after reading
it. A zero intersection excludes all these machines, regardless of
initial state. This can use shorter windows than a complete catalogue
of six-bit words.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Filter.Three
open Center.Masks (full zeroes zeroes_bit)
open Plan.Packed (pack pack_bit pack_lt)

abbrev M := Machine (Fin 3) Bool
abbrev State := Option (Fin 3)
abbrev Block := State → Nat

def lo : State → Bool
  | none => true
  | some s => decide (s.val=1)

def hi : State → Bool
  | none => true
  | some s => decide (s.val=2)

def lane (m : M) := pack (fun j =>
  let q : Fin 3 := ⟨j/4%3,Nat.mod_lt _ (by decide)⟩
  let b := decide (2≤j%4)
  if j%2=0 then lo (m.next q b) else hi (m.next q b)) 12

def slot (q : Fin 3) (b : Bool) := 4*q.val + 2*b.toNat

theorem three (q : Fin 3) : q=0 ∨ q=1 ∨ q=2 := by
  by_cases h : q.val=0
  · exact .inl (Fin.ext h)
  by_cases e : q.val=1
  · exact .inr (.inl (Fin.ext e))
  exact .inr (.inr (Fin.ext (by change q.val=2;omega)))

theorem lane_low (m : M) (q : Fin 3) (b : Bool) :
    (lane m).testBit (slot q b) = lo (m.next q b) := by
  rcases three q with rfl|rfl|rfl <;> cases b <;> rw [lane,pack_bit] <;> rfl

theorem lane_high (m : M) (q : Fin 3) (b : Bool) :
    (lane m).testBit (slot q b+1) = hi (m.next q b) := by
  rcases three q with rfl|rfl|rfl <;> cases b <;> rw [lane,pack_bit] <;> rfl

def choose (mask x y : Nat) := (mask &&& x) ||| ((full 12 ^^^ mask) &&& y)

theorem choose_bit (mask x y : Nat) {j : Nat} (hj : j<2^12) :
    (choose mask x y).testBit j =
      if mask.testBit j then x.testBit j else y.testBit j := by
  cases e : mask.testBit j <;>
    simp [choose,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_and,e,Center.Masks.full_bit,hj]

def pre (b : Bool) (F : Block) : Block
  | none => F none
  | some q =>
    let a := zeroes 12 (slot q b)
    choose (zeroes 12 (slot q b+1))
      (choose a (F (some 0)) (F (some 1))) (choose a (F (some 2)) (F none))

theorem pre_bit (m : M) (q : State) (b : Bool) (F : Block) :
    (pre b F q).testBit (lane m) =
      (F (q.bind fun s => m.next s b)).testBit (lane m) := by
  cases q with
  | none => rfl
  | some q =>
    have h : lane m < 2^12 := pack_lt ..
    have e : slot q b+1<12 := by unfold slot; cases b <;> simp [Bool.toNat] <;> omega
    rw [pre,Option.some_bind,choose_bit _ _ _ h,choose_bit _ _ _ h,choose_bit _ _ _ h,
      zeroes_bit e h,zeroes_bit (by omega) h,lane_low,lane_high]
    cases g : m.next q b with
    | none => rfl
    | some s => rcases three s with rfl|rfl|rfl <;> rfl

def reach : Nat → Block
  | 0 => fun q => if q.isNone then full 12 else 0
  | d+1 => fun q => pre false (reach d) q ||| pre true (reach d) q

theorem reach_bit (m : M) (q : State) (w : List Bool) (d : Nat)
    (len : w.length≤d) (h : m.read q w=none) :
    (reach d q).testBit (lane m) = true := by
  induction d generalizing q w with
  | zero =>
    rw [List.length_eq_zero_iff.mp (by omega : w.length=0),Machine.read] at h
    rw [h,reach]
    simp [Center.Masks.full_bit,show lane m < 2^12 from pack_lt ..]
  | succ d ih =>
    rw [reach,Nat.testBit_or,pre_bit,pre_bit,Bool.or_eq_true]
    cases w with
    | nil =>
      rw [Machine.read] at h
      subst q
      exact .inl (ih none [] (by simp) rfl)
    | cons b w =>
      rw [Machine.read] at h
      rw [List.length_cons] at len
      cases b
      · exact .inl (ih _ w (by omega) h)
      · exact .inr (ih _ w (by omega) h)

def survive : List Bool → Block
  | [] => fun q => if q.isNone then 0 else reach 3 q
  | b::w => pre b (survive w)

theorem survive_bit (m : M) (q : State) (w : List Bool)
    (h : m.Open (m.read q w)) : (survive w q).testBit (lane m) = true := by
  induction w generalizing q with
  | nil =>
    rw [Machine.read] at h
    obtain ⟨q,rfl,e⟩ := h
    have cov (s : Fin 3) (_ : m.Live s) : s∈([0,1,2] : List (Fin 3)) := by
      rcases three s with rfl|rfl|rfl <;> simp
    obtain ⟨v,len,z⟩ := m.shortest [0,1,2] cov e
    exact reach_bit m _ v 3 len z
  | cons b w ih =>
    rw [survive,pre_bit]
    exact ih _ h

def available (w : List Bool) :=
  survive w (some 0) ||| survive w (some 1) ||| survive w (some 2)

def common : List (List Bool) → Nat
  | [] => full 12
  | w::ws => available w &&& common ws

variable {W : Type} {P : W → Prop} {feed : W → Nat → Bool}

theorem necessary {m : M} (e : m.Exact P feed) {s : Nat → Bool} {t : Nat}
    {w : List Bool} (h : Pending P feed s (t+w.length)) (a : slice s t w.length=w) :
    (available w).testBit (lane m)=true := by
  have active := Machine.pending e h
  rw [Machine.state_add,a] at active
  obtain ⟨q,eq,_⟩ := m.earlier active
  rw [eq] at active
  have b := survive_bit m (some q) w active
  rw [available,Nat.testBit_or,Nat.testBit_or,Bool.or_eq_true,Bool.or_eq_true]
  rcases three q with rfl|rfl|rfl
  · exact .inl (.inl b)
  · exact .inl (.inr b)
  · exact .inr b

theorem impossible (m : M) (ws : List (List Bool)) (blocked : common ws=0)
    (seen : ∀ w∈ws, ∃ s t, Pending P feed s (t+w.length) ∧ slice s t w.length=w) :
    ¬m.Exact P feed := by
  intro e
  have h (xs : List (List Bool)) (incl : xs ⊆ ws) :
      (common xs).testBit (lane m) = true := by
    induction xs with
    | nil => simp [common,Center.Masks.full_bit,show lane m < 2^12 from pack_lt ..]
    | cons w xs ih =>
      obtain ⟨s,t,h,a⟩ := seen w (incl (by simp))
      rw [common,Nat.testBit_and,Bool.and_eq_true]
      exact ⟨necessary e h a,ih (fun _ hx => incl (List.mem_cons_of_mem _ hx))⟩
  have := h ws (fun _ hx => hx)
  rw [blocked,Nat.zero_testBit] at this
  contradiction

end Rule30.Rotor.Front.Pair.Compass.Queue.Filter.Three
