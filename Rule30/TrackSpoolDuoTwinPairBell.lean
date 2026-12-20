import Rule30.TrackSpoolDuoTwinPairStep

/-! All-time fixed alarm after two arbitrary two-counter
instructions. The two physical decision bits are visible at
neighboring register cells, and the installed judge acts on
exactly that pair. Only the old PC and per-token gates are
installed. The eastern tail remains open. -/
namespace Rule30.TrackSpool.Duo.Twins.Pair
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open LampStop
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 450000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) (q : Fin n)
  (u v : Twin.Bank)

def count := u.length+1+v.length
def board := Bank.board Bank.zero (slots p q u v) (stop p q)
def Ready (x : Row) := ∀i<Bank.cut (count u v),x i=board p q u v i
def read (x : Row) (m : Nat) := Bank.pair x m m 0

theorem width : (slots p q u v).length=count u v := by
  simp [slots,script,front,back,count]
  omega

theorem installed : Ready p q u v (board p q u v) := fun _ _ => rfl

theorem exterior :
    (∃j,HiddenTile.Restart.Past (board p q u v) j) ∧
    ∀i,Bank.cut (count u v)≤i → board p q u v i=false := by
  obtain ⟨a,b⟩ := Bank.fixed Bank.zero (slots p q u v) (stop p q)
  rw [width] at b
  exact ⟨⟨_,a⟩,b⟩

variable {u v} {x : Row}

theorem result (d : Ready p s.pc u v x) (a : Twin.Fit s u) (b : Twin.Fit s v)
    (l : ¬Two.stopped p s) :
    let m := count u v
    read x m=pairValue p s ∧
    after p s.pc (read x m)=(Two.step p (Two.step p s)).pc ∧
    (∀t,detector.fires (Rule30.run x t) ↔
      t=Bank.date m ∧ Two.stopped p (Two.step p (Two.step p s))) := by
  have f := Bank.openFires (x:=x) Bank.zero (slots p s.pc u v) (stop p s.pc)
    (by rw [width];exact d)
  have k := Bank.openRead (x:=x) Bank.zero (slots p s.pc u v) [] (stop p s.pc)
    (by rw [List.append_nil,width];exact d)
  rw [List.append_nil,List.length_nil,width,run p s a b l] at k
  refine ⟨k,?_,?_⟩
  · dsimp only [read]
    rw [k,destination]
  intro t
  rw [f,width,run p s a b l,halted]

theorem detectorPair (a : Twin.Fit s u) (b : Twin.Fit s v) (l : ¬Two.stopped p s) (t : Nat) :
    detector.fires (Rule30.run (board p s.pc u v) t) ↔
      t=Bank.date (count u v) ∧ Two.stopped p (Two.step p (Two.step p s)) :=
  (result p s (installed p _ _ _) a b l).2.2 t

end Rule30.TrackSpool.Duo.Twins.Pair
