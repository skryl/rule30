import Rule30.TrackPairReadCalendar

/-! Compute one site directly from the absolute strobe number.
Sampling is strictly read-only. The clock never consults a previous
cell or the installed word. -/
namespace Rule30.TrackPairRead.Serial
open Rotor.Front.Pair.Compass
open Queue (Panel panel)
open Pulse (Word)
set_option Elab.async false
set_option maxHeartbeats 1500000

def beginAt (p : CTS.Program) (z : Word) := start (base (panel p) z)
def offset (q : Panel) (i : Nat) := q.source-i-1
def nilRay (p : CTS.Program) := Queue.stop p+1

def select (p : CTS.Program) (t : Nat) (z : Word) (i : Nat) : Int :=
  if t=beginAt p z then (panel p).source
  else if i<capacity (panel p) z ∧ ready p z ∧
    (t=day p z i false ∨ t=day p z i true) then offset (panel p) i
  else nilRay p

def ray (p : CTS.Program) (t : Nat) : Int :=
  let z := label (panel p) (epoch t)
  select p t z (epoch t-base (panel p) z)

def position (p : CTS.Program) (t : Nat) : Int := ray p t+↑((panel p).P*t)

def signal (p : CTS.Program) (x : Row) (t : Nat) :=
  run x ((panel p).P*t) (position p t)

def value (p : CTS.Program) (x : Row) (z : Word) (i : Nat) (a : Bool) :=
  (panel p).after x (date p z a) (offset (panel p) i)

variable {q : Panel} {p : CTS.Program} {z : Word} {i t : Nat}

theorem deep (q : Panel) (e : Nat) : q.tap e<q.source-e := by
  induction e with
  | zero => have := q.geometry 0;omega
  | succ e ih => have h : q.tap (e+1)<q.tap e := q.decreasing (Nat.lt_succ_self e);omega

theorem same (v : Nat) (a : Bool) (s : Nat) (e : Nat) (l : i<e) :
    q.after (q.stream s) (appointed e v a) (offset q i)=
    q.after (q.stream s) v (offset q i) := by
  have h : q.tap e<offset q i := by have := deep q e;unfold offset;omega
  have m : 4^e=2^e*2^e := by rw [←Nat.pow_add,←Nat.two_mul,Nat.pow_mul]
  rw [q.clock,q.clock,appointed,←Nat.add_assoc,m,Nat.mul_assoc]
  exact q.periodic _ _ _ _ h

theorem actual (p : CTS.Program) (w : Word) (t : Nat) :
    signal p ((Queue.code p).row w) t=
      (panel p).after ((Queue.code p).row w) t (ray p t) := rfl

theorem away (p : CTS.Program) (w : Word) (t : Nat) :
    (panel p).after ((Queue.code p).row w) t (nilRay p)=false := by
  rw [Queue.encoded]
  exact (Pulse.dark (j:=Queue.stop p) (fun k l => Queue.outside p w k (.inr l))
    ((panel p).P*t)).2 _ (by unfold nilRay;omega)

theorem marker (p : CTS.Program) (w z : Word) :
    signal p ((Queue.code p).row w) (beginAt p z)=true := by
  have l := (room (panel p) z).1
  have e : label (panel p) (base (panel p) z)=z := valid l
  have c : epoch (beginAt p z)=base (panel p) z := startCode _
  rw [actual]
  simp only [ray,c,e,select,if_true,Queue.encoded,Queue.install,Queue.Panel.deck,
    (panel p).clock]
  exact (((panel p).blank 0 _).mp (((panel p).reset _ 0).mpr (by simp))).1

theorem later (r : ready p z) (i : Nat) (a : Bool) :
    beginAt p z<day p z i a :=
  Nat.lt_of_le_of_lt (ordered (Nat.le_add_right ..)) (window r i a).1

theorem sample (w : Word) (l : live p z i) (a : Bool) :
    signal p ((Queue.code p).row w) (day p z i a)=
    value p ((Queue.code p).row w) z i a := by
  have n := Nat.ne_of_gt (later l.2 i a)
  have e : ray p (day p z i a)=offset (panel p) i := by
    simp only [ray,dayCode l.2,valid l.1]
    rw [slot,Nat.add_sub_cancel_left,select,if_neg n,if_pos]
    exact ⟨l.1,l.2,by cases a <;> simp⟩
  rw [actual,e,value,Queue.encoded,Queue.install,Queue.Panel.deck,day]
  have := (room (panel p) z).2
  exact same _ _ _ _ (by unfold slot;omega)

theorem high (p : CTS.Program) (w : Word) (t : Nat) :
    signal p ((Queue.code p).row w) t=true ↔
    (∃z,t=beginAt p z) ∨
    (∃z i a,live p z i ∧ t=day p z i a ∧ value p ((Queue.code p).row w) z i a=true) := by
  constructor
  · intro h
    have g := h
    rw [actual] at g
    let z := label (panel p) (epoch t)
    let i := epoch t-base (panel p) z
    change (panel p).after _ t (select p t z i)=true at g
    unfold select at g
    split at g
    · exact .inl ⟨z,by assumption⟩
    split at g
    · rename_i k
      obtain ⟨x,y,u|u⟩ := k
      · rw [u] at h
        exact .inr ⟨_,_,false,⟨x,y⟩,u,(sample w ⟨x,y⟩ false).symm.trans h⟩
      · rw [u] at h
        exact .inr ⟨_,_,true,⟨x,y⟩,u,(sample w ⟨x,y⟩ true).symm.trans h⟩
    rw [away] at g
    contradiction
  rintro (⟨z,rfl⟩|⟨z,i,a,l,rfl,h⟩)
  · exact marker p w z
  exact (sample w l a).trans h

end Rule30.TrackPairRead.Serial
