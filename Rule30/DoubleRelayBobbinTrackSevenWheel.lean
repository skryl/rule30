import Rule30.ForwardLoomB75DiagonalAlarm

/-! A common one-column hardware implementation for seven-phase
policies. The schedule is independent of the eastern continuation. -/
namespace Rule30.TrackChime.Seven.Wheel
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready code place placed repeating limit)
open Routing.Op (LeftEq)
open ForwardLoom.B75.Diagonal (Policy data enable encode cue activeBit slot slotSame
  blank detector report agrees)
open Trio (State)
open Beacon.Long (test count)
set_option Elab.async false
set_option maxHeartbeats 1500000

abbrev Phase := Fin 7

structure Program where
  next : Phase → State → Bool → State
  closed : ∀r b, next r 3 b=3

def date (n : Nat) := 1048576*n
def phase (n : Nat) : Phase := ⟨date n%7,by omega⟩

def policy (p : Program) (r : Phase) : Policy where
  next _ := p.next r
  closed _ := p.closed r

def tape (p : Program) (m : Nat) := slot (policy p (phase m)) 0
def layers (p : Program) (m : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => tape p m (layers p (m+1) k)

def control (p : Program) (m : Nat) : Row := fun j =>
  if j<0 then layers p m ((-j).toNat/1048576+1) j else false

def install (p : Program) (east : Row) : Row := fun j =>
  if j<0 then control p 0 j else if j<↑(Holly.Home.Sixteen.span (encode 0))
    then (code (encode 0)).testBit j.toNat else east (j-↑(Holly.Home.Sixteen.span (encode 0)))

def Armed (p : Program) (x : Row) := Ready x (control p 0) (encode 0)
def scan (p : Program) (u : Nat → Bool) : Nat → State
  | 0 => 0
  | n+1 => p.next (phase n) (scan p u n) (u n)

abbrev reg (p : Program) (x : Row) := scan p (data x)
variable {p : Program} {x : Row} {m n t : Nat}

theorem stable (m i k : Nat) (j : Int) (l : j<0)
    (a : -j≤1048576*↑i) (b : -j≤1048576*↑k) :
    layers p m i j=layers p m k j := by
  induction i generalizing m k j with
  | zero => omega
  | succ i ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [layers,layers]
      apply slotSame _ _ l
      intro u hj q
      exact ih _ _ _ q (by omega) (by omega)

theorem released (m : Nat) : LeftEq (control p m) (tape p m (control p (m+1))) := by
  intro j l
  rw [control,if_pos l,layers]
  apply slotSame _ _ l
  intro u hj q
  rw [control,if_pos q]
  exact stable (p:=p) _ _ _ _ q (by omega) (by omega)

theorem ready (p : Program) (east : Row) : Armed p (install p east) := by
  constructor
  · intro j l
    rw [install,if_pos l]
  intro k l
  rw [install,if_neg (by omega),if_pos (by omega),Int.zero_add]
  rfl

theorem free (p : Program) (east : Row) (j : Int) (l : 0≤j) :
    install p east (↑(Holly.Home.Sixteen.span (encode 0))+j)=east j := by
  rw [install,if_neg (by omega),if_neg (by omega),show
    (↑(Holly.Home.Sixteen.span (encode 0)):Int)+j-↑(Holly.Home.Sixteen.span (encode 0))=j by omega]

theorem visit (g : Armed p x) (m : Nat) :
    Ready (run x (1048576*m)) (control p m) (encode (reg p x m)) := by
  induction m with
  | zero => exact g
  | succ m ih =>
    rw [Nat.mul_succ,run_add,reg,scan,data,run_add]
    exact ForwardLoom.B75.Diagonal.step (p:=policy p (phase m)) (h:=0) (s:=reg p x m) ⟨ih.base.trans (released (p:=p) m),ih.word⟩

theorem loaded (g : Armed p x) (m : Nat) :
    Ready (run x (1048576*m)) (tape p m (control p (m+1))) (encode (reg p x m)) :=
  ⟨(visit g m).base.trans (released (p:=p) m),(visit g m).word⟩

theorem line (g : Armed p x) (m : Nat) :
    data x m=activeBit (reg p x m) (cue (run x (1048576*m)) (reg p x m)) ∧
    enable x m=decide (reg p x m≠3) := by
  rw [data,enable,run_add,run_add]
  exact report (loaded g m)

theorem watch (g : Armed p x) (dense : Bool) (m u : Nat) (l : u<1048576) :
    test count dense x (1048576*m+u) ↔ reg p x m=3 ∧ u=15679 := by
  have b := blank (loaded g (m+1))
  rw [Nat.mul_succ,run_add] at b
  rw [Beacon.Long.shift]
  exact detector (loaded g m) b _ l

theorem sensor (g : Armed p x) (dense : Bool) (t : Nat) :
    test count dense x t ↔ ∃m,t=1048576*m+15679 ∧ reg p x m=3 := by
  constructor
  · intro a
    obtain ⟨p,q⟩ := (watch g dense (t/1048576) (t%1048576) (by omega)).mp
      (by rw [Nat.div_add_mod];exact a)
    exact ⟨_,by omega,p⟩
  rintro ⟨m,rfl,p⟩
  exact (watch g _ _ _ (by decide)).mpr ⟨p,rfl⟩


theorem repeatPhase (m : Nat) : phase (m+7)=phase m := by
  apply Fin.ext
  change date (m+7)%7=date m%7
  unfold date
  omega

theorem periodic (m : Nat) : control p (m+7)=control p m := by
  have a (n k : Nat) : layers p (k+7) n=layers p k n := by
    induction n generalizing k with
    | zero => rfl
    | succ n ih =>
      rw [layers,layers,tape,tape,repeatPhase,show k+7+1=k+1+7 by omega,ih]
  funext j
  rw [control,control,a]

def round := 1048576*7

theorem exterior (p : Program) :
    ∃a z,0<z ∧ a+z≤limit round round ∧ Birch.Exterior (control p 0) a z := by
  have z : Armed p (place (control p 0) (encode 0)) := placed _ _
  have e := (visit z 7).base
  rw [show control p 7=control p 0 from periodic (p:=p) 0] at e
  apply repeating (i:=encode 0) (by decide) (by unfold round;omega)
  intro j l
  rw [Fir.view,Int.sub_self,Int.zero_add]
  exact e _ l

end Rule30.TrackChime.Seven.Wheel
