import Rule30.TagRelayVetoPair

/-! Exactly two literal input sites. The six initial commands receive
independent cells 36 and 38 and deliver the ordinary register at 78.
The western continuation is arbitrary. -/
namespace Rule30.TagRelay.Veto.Pins
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Head (triple)
open Ivy.Bud (Stored check)
open Fir (view)

def commands := [327684,327684,327684,389105,327684,327684]
def raw (a b : Bool) := 1400+a.toNat+4*b.toNat
def steps (a b : Bool) : Two.Feedback.Control.Dense.Steps :=
  [[(13,"33313"),(12,"13333"),(11,"13333"),(11,"31333"),(12,"31333"),(11,"13333")],
   [(13,"31333"),(12,"13333"),(11,"1131133"),(10,"13333"),(11,"13333"),(11,"13333")],
   [(15,"33313"),(16,"13333"),(18,"31333"),(17,"33133"),(17,"31333"),(16,"33313")],
   [(15,"31333"),(15,"13333"),(14,"31333"),(15,"33133"),(15,"33331"),(15,"33133")]][2*a.toNat+b.toNat]!

def face (y : Row) (a b : Bool) : Row := fun j =>
  if j<36 then batch commands y (j-36) else (raw a b).testBit (j-36).toNat
def date (k : Nat) := 78+anchor k
def west := fun (r s : Nat) => Radix.Station.deck (program r s) 0
def board (r s : Nat) (a b : Bool) := face (west r s) a b

set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

theorem safe : commands.all guard=true := by
  have h : guard 327684=true := by simpa [cmds] using Holly.safe 0
  have e : guard 389105=true := by simpa [cmds,h] using Holly.safe 2
  simp [commands,h,e]

theorem checked (a b : Bool) :
    check (Holly.width (entry (triple a b true))) (data (entry (triple a b true)))
      commands (steps a b) 11 (raw a b)=true := by decide +revert +kernel

theorem mounted (y : Row) (a b : Bool) :
    Stored (view (face y a b) 36) (batch commands y) 11 (raw a b) := by
  constructor
  · intro j l
    rw [view,face,if_pos (by omega),show (36:Int)+j-36=j by omega]
  intro j _
  rw [view,face,if_neg (by omega),show (36+(0+(↑j:Int))-36).toNat=j by omega]

theorem restored (y : Row) (a b : Bool) : Packet (run (face y a b) 78) y (triple a b true) := by
  have h := route safe (mounted y a b) (checked a b)
  have e : Recurrent.frame (view (face y a b) 36) commands.length=run (face y a b) 78 := by
    funext j
    rw [Recurrent.frame,Fir.view_run,view,show commands.length=6 by decide,
      show (36:Int)+(j-6*↑(6:Nat))=j by omega]
  rwa [e] at h

theorem literal (y : Row) (a b : Bool) : face y a b 36=a ∧ face y a b 38=b := by
  rw [face,if_neg (by decide),face,if_neg (by decide)]
  cases a <;> cases b <;> decide

theorem blank (y : Row) (a b : Bool) (j : Int) (h : 47≤j) : face y a b j=false := by
  rw [face,if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le ((by decide : ∀a b,raw a b<2^11) a b)
    (Nat.pow_le_pow_right (by decide) (by omega))

theorem common (y : Row) (a b c d : Bool) (j : Int) :
    face y a b j≠face y c d j ↔ (j=36 ∧ a≠c) ∨ (j=38 ∧ b≠d) := by
  by_cases e : 47≤j
  · simp [blank _ _ _ _ e,show j≠36 by omega,show j≠38 by omega]
  by_cases l : j<36
  · simp [face,l,show j≠36 by omega,show j≠38 by omega]
  have v : ∀a b c d : Bool,∀i : Fin 11,
      (raw a b).testBit i.val≠(raw c d).testBit i.val ↔
        (i.val=0 ∧ a≠c) ∨ (i.val=2 ∧ b≠d) := by decide +kernel
  simp only [face,if_neg l]
  have q := v a b c d ⟨(j-36).toNat,by omega⟩
  simpa only [show (j-36).toNat=0 ↔ j=36 by omega,show (j-36).toNat=2 ↔ j=38 by omega] using q

theorem early {x : Row} {i : Value} {t : Nat}
    (h : ∀u,u≤52117 → run x (1043+u) sensor=beat (label i) u)
    (b : run x 980 sensor=false) (l : t<78) : ¬found x t := by
  intro q
  let d := 1043-t
  have e : t+d=1043 := by unfold d;omega
  apply conflict (label i) (d:=d) (by omega)
  · intro j
    rw [←q _ (by omega),←Nat.add_assoc,e,h _ (by omega)]
  intro _
  rw [←q _ (by omega),show t+(d-63)=980 by omega,b]

theorem earlier {x : Row} {r s t : Nat} {a b : Bool}
    (g : Loaded (run x 78) r s a b) (l : t<78) : ¬found x t := by
  apply early (i:=triple a b true) _ _ l
  · intro u v
    have z := Radix.Station.Ready.hears g 0 u v
    rw [←run_add,←Nat.add_assoc,show 78+anchor 0=1043 by decide] at z
    exact z
  have z := (Radix.Station.Ready.round g).blank
  rw [←run_add] at z
  exact z

theorem loaded (r s : Nat) (a b : Bool) : Loaded (run (board r s a b) 78) r s a b :=
  restored _ _ _

theorem vertical (r s : Nat) (a b : Bool) (t : Nat) :
    found (board r s a b) t ↔ ∃k,t=date k ∧ QueueVeto.trial r s<k ∧ alert a b=true := by
  by_cases l : t<78
  · refine iff_of_false (earlier (loaded r s a b) l) ?_
    rintro ⟨m,rfl,_⟩;unfold date at l;omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  have e : found (board r s a b) (78+u) ↔ found (run (board r s a b) 78) u := by
    simp only [found,Nat.add_assoc,run_add]
  simp only [e,(loaded r s a b).temporal,hit,date,Nat.add_left_cancel_iff]

theorem spatial (r s : Nat) (a b : Bool) (t : Nat) :
    detector.fires (run (board r s a b) t) ↔ found (board r s a b) t := by
  refine ⟨confirmed,?_⟩
  rw [vertical]
  rintro ⟨k,rfl,u,v⟩
  rw [date,run_add,(loaded r s a b).spatial]
  exact ⟨k,rfl,u,v⟩

end Rule30.TagRelay.Veto.Pins
