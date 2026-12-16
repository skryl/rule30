import Rule30.QueueDialDualFilm

/-! The delayed guard, including recognition of the physical
continuations after a diagnostic change of the route bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
open Vote (Bits)
open Ruler (frame)
open Plan.Packed (ones_bit)

def seen (x : Row) (u : Nat) :=
  cells.all fun i => x (Common.pin+↑i)==u.testBit i

def test (x : Row) (b c : Bool) := seen x (template b c)

def other (b c : Bool) : Nat :=
  if c then (if b then 0x35f6f5ee51533cb else 0x35f6f5ee5153384)
  else if b then 0x35f6f5ee5175366 else 0x35f6f5ee5175302

def listing : List Nat :=
  [other false false,other false true,other true false,other true true]

def guard (x : Row) (v : Bits) :=
  test (Solo.view x) v.b v.c &&
    (List.range 13).all fun i => x (5+↑i)==(key v).testBit i

def steady (x : Row) := Vote.cube.any fun v => guard x v && accepts v (Solo.low x)
def correction (x : Row) := listing.any (seen (Solo.view x))
def late (x : Row) := steady x || correction x

def strobe (x : Row) := if x 35 then Solo.strobe x else late x
def result (x : Row) :=
  if x 35 then !(x 18 && x 24) else (x 18 ^^ x 34) && x 24
def alarm (x : Row) := strobe x && result x

private theorem columnBit (w t i : Nat) (l : i<58) :
    (Common.column w i).testBit (t%Common.span)=true ↔ frame Common.core.x t (Common.pin+↑i)=w.testBit i := by
  rw [Common.observed _ _ l,Common.column]
  cases h : w.testBit i
  · rw [if_neg (by decide),Nat.testBit_xor,ones_bit,
      decide_eq_true (Nat.mod_lt _ (by decide : 0<Common.span))]
    cases (Common.film i).testBit (t%Common.span) <;> decide
  rw [if_pos rfl]

private theorem window (w t : Nat) (xs : List Nat) (u : ∀i∈xs,i<58) :
    (Common.times w xs).testBit (t%Common.span)=true ↔
    ∀i∈xs,frame Common.core.x t (Common.pin+↑i)=w.testBit i := by
  induction xs with
  | nil =>
    rw [Common.times,ones_bit,decide_eq_true (Nat.mod_lt _ (by decide : 0<Common.span))]
    simp
  | cons i xs ih =>
    rw [Common.times,Nat.testBit_and,Bool.and_eq_true,columnBit w t i (u i (by simp)),
      ih (fun j h => u j (by simp [h]))]
    simp

theorem guardTimes (b c : Bool) (t : Nat) :
    test (frame Common.core.x t) b c=true ↔
    residue false b c=t%Common.span ∨ residue true b c=t%Common.span := by
  have u : ∀i∈cells,i<58 := by
    intro i g
    exact List.mem_range.mp (List.mem_filter.mp g).1
  simp only [test,seen,List.all_eq_true,beq_iff_eq]
  rw [←window _ t cells u,visible,expected,Nat.testBit_or,
    Nat.testBit_two_pow,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq,decide_eq_true_eq]

variable (v w : Bits)

theorem bound : Common.start v≤tick w ∧ tick w<Common.cycle := by
  have a := (Common.initial v).1
  have u : 16352≤tick w ∧ tick w<Common.cycle := by
    rcases w with ⟨x,y,z⟩
    cases x <;> cases y <;> cases z <;> decide +kernel
  unfold Common.start
  omega

theorem whenEq : when v w=tick w-Common.start v := by
  have p := (Solo.bound v w).1
  unfold when tick Solo.when
  omega

theorem self : when v v=date v := by rw [when,Solo.self,date]

private theorem highGuard (u t : Nat) :
    seen (Solo.view (frame (Solo.row v) t)) u=
      seen (frame Common.core.x (Solo.phase v+t)) u := by
  apply Bool.eq_iff_iff.mpr
  simp only [test,seen,List.all_eq_true,beq_iff_eq]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro _
  rw [Solo.align v t _ (by unfold Tall.base;omega)]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 8000000 in
private theorem impossible : listing.all (fun u => Common.times u cells==0)=true := by
  decide +kernel

theorem closed (t : Nat) : correction (frame (Solo.row v) t)=false := by
  rw [←Bool.not_eq_true,correction,List.any_eq_true]
  rintro ⟨u,h,g⟩
  rw [highGuard] at g
  simp only [seen,List.all_eq_true,beq_iff_eq] at g
  have p := beq_iff_eq.mp (List.all_eq_true.mp impossible u h)
  have z := (window u _ cells (fun _ l => List.mem_range.mp (List.mem_filter.mp l).1)).mpr g
  rw [p,Nat.zero_testBit] at z
  contradiction

private theorem narrowed (d : Bool) (t : Nat)
    (h : residue d w.b w.c=t%Common.span) :
    filtered w (t%Common.cycle)=true ↔ t%Common.cycle=(Solo.shift+tick w)%Common.cycle := by
  let i := (t%Common.cycle)/Common.span
  have l : i<16 := by unfold i Common.cycle Common.span;omega
  have z := calibrate w.a w.b w.c d ⟨i,l⟩
  have u : carry ⟨d,w.b,w.c⟩ i=t%Common.cycle := by
    unfold carry i
    unfold residue at h
    rw [h]
    unfold Common.cycle Common.span
    omega
  change filtered w (carry ⟨d,w.b,w.c⟩ i)=
    (carry ⟨d,w.b,w.c⟩ i==(Solo.shift+tick w)%Common.cycle) at z
  rw [u] at z
  rw [z,beq_iff_eq]

private theorem stamp (t : Nat) :
    guard (frame (Solo.row v) t) w=true ↔
    test (frame Common.core.x (Solo.phase v+t)) w.b w.c=true ∧
    filtered w ((Solo.phase v+t)%Common.cycle)=true := by
  have z (i : Nat) (h : i<13) : frame (Solo.row v) t (5+↑i)=
      Tall.inspect ((Solo.phase v+t)%Common.cycle) i := by
    rw [Solo.rebase _ _ _ (by omega),show Tall.base+(5+↑i-5)=Tall.base+↑i by omega,
      Tall.lower _ _ h]
  simp only [guard,test,highGuard,Bool.and_eq_true,filtered,List.all_eq_true,
    List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨a,fun i h => (z i h).symm.trans (b i h)⟩
  rintro ⟨a,b⟩
  exact ⟨a,fun i h => (z i h).trans (b i h)⟩

private theorem cancel (a b t : Nat) (l : a≤b) (u : b<Common.cycle) :
    (Solo.shift+a+t)%Common.cycle=(Solo.shift+b)%Common.cycle ↔ t%Common.cycle=b-a := by
  unfold Solo.shift Common.cycle at *
  omega

theorem visitor (t : Nat) :
    guard (frame (Solo.row v) t) w=true ↔ t%Common.cycle=when v w := by
  rw [stamp,guardTimes]
  have q : (Solo.phase v+t)%Common.cycle=(Solo.shift+tick w)%Common.cycle ↔
      t%Common.cycle=when v w :=
    by rw [whenEq];exact cancel _ _ _ (bound v w).1 (bound v w).2
  constructor
  · rintro ⟨h,p⟩
    apply q.mp
    rcases h with e|e
    · exact (narrowed w false _ e).mp p
    exact (narrowed w true _ e).mp p
  intro p
  have a : residue w.a w.b w.c=(Solo.phase v+t)%Common.span := by
    change tick w%Common.span=(Solo.phase v+t)%Common.span
    have e := q.mpr p
    unfold Common.cycle Solo.shift at e
    unfold Common.span
    omega
  refine ⟨?_,(narrowed w _ _ a).mpr (q.mpr p)⟩
  cases e : w.a <;> rw [e] at a <;> simp [a]

theorem phaseAt (t : Nat) (h : t%Common.cycle=when v w) :
    tick w%Common.span=(Solo.phase v+t)%Common.span := by
  rw [whenEq] at h
  have e := (cancel _ _ t (bound v w).1 (bound v w).2).mpr h
  unfold Common.cycle Solo.shift at e
  unfold Solo.phase Common.span Solo.shift
  omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Dual
