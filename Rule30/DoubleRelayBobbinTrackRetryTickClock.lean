import Rule30.DoubleRelayBobbinTrackRetryRailSeekEdit

/-! A contact date contains a phase, a control word and a stage.
The leading bit gives the field width and stage. The same clock
recovers the word without knowing the number of previous contacts. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
open Rail.Seek (Memory)
set_option Elab.async false

def tag : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

def unpackTag (v : Nat) : Option Bool :=
  if v=0 then none else some (decide (v=2))

def code (u : Memory) (x : Bool) := 6*u.value+2*tag u.pending+x.toNat
def read (a : Nat) : Memory := ⟨a/6,unpackTag (a%6/2)⟩
def saved (a : Nat) := decide (a%2=1)

theorem code_le (u : Memory) (x : Bool) : code u x≤6*u.value+5 := by
  rcases u with ⟨v,_|b⟩
  · cases x <;> simp [code,tag]
  cases b <;> cases x <;> simp [code,tag]

theorem recover (u : Memory) (x : Bool) : read (code u x)=u ∧ saved (code u x)=x := by
  have h : tag u.pending≤2 := by cases u.pending with
    | none => decide
    | some b => cases b <;> decide
  have g : x.toNat≤1 := by cases x <;> decide
  have y : unpackTag (tag u.pending)=u.pending := by
    cases u.pending with
    | none => rfl
    | some b => cases b <;> rfl
  rw [read,show code u x/6=u.value by unfold code;omega,
    show code u x%6/2=tag u.pending by unfold code;omega,y]
  refine ⟨rfl,?_⟩
  rw [saved,show code u x%2=x.toNat by unfold code;omega]
  cases x <;> rfl

def issue (m : Nat) (stage : Bool) (a x : Nat) :=
  x+2^m*(a+2^m*(1+stage.toNat))

def bits (t : Nat) := t.log2/2
def last (t : Nat) := decide (t.log2%2=1)
def field (t : Nat) := t/2^bits t%2^bits t

theorem base (m : Nat) (s : Bool) : 2^(2*m+s.toNat)=2^m*(2^m*(1+s.toNat)) := by
  rw [Nat.two_mul,Nat.pow_add,Nat.pow_add,Nat.mul_assoc]
  cases s <;> rfl

theorem lower (m : Nat) (s : Bool) (a x : Nat) : 2^(2*m+s.toNat)≤issue m s a x := by
  rw [issue,Nat.mul_add _ a,base]
  omega

theorem upper {m a x : Nat} (s : Bool) (h : a<2^m) (l : x<2^m) :
    issue m s a x<2^(2*m+s.toNat+1) := by
  have b := Nat.mul_le_mul_left (2^m) (show a+1≤2^m from h)
  rw [Nat.mul_succ] at b
  have c : 2^m*2^m≤2^m*(2^m*(1+s.toNat)) :=
    Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
  rw [issue,Nat.mul_add _ a,Nat.pow_succ,base]
  omega

theorem exponent {m a x : Nat} (s : Bool) (h : a<2^m) (l : x<2^m) :
    (issue m s a x).log2=2*m+s.toNat := by
  have g := lower m s a x
  have y := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) g)
  exact Nat.eq_of_le_of_lt_succ ((Nat.le_log2 y).mpr g) ((Nat.log2_lt y).mpr (upper s h l))

theorem extract {m a x : Nat} (s : Bool) (h : a<2^m) (l : x<2^m) :
    bits (issue m s a x)=m ∧ last (issue m s a x)=s ∧ field (issue m s a x)=a := by
  have f : bits (issue m s a x)=m := by
    rw [bits,exponent s h l]
    cases s <;> simp <;> omega
  refine ⟨f,?_,?_⟩
  · rw [last,exponent s h l]
    cases s <;> simp <;> omega
  rw [field,f,issue,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),
    Nat.div_eq_of_lt l,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

end Rule30.DoubleRelay.Bobbin.Track.Retry.Tick
