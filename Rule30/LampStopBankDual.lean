import Rule30.TrackSpoolDuoTwinPairCut
import Rule30.LampStopBankTwinResult

/-!
An alternative first strip for two successive counter commands.
Factor each token into two actions. The first updates the raw low
bit, the second counts that output when required. An unselected
token uses two copies of the same involution. The timing does not
depend on the contents of either bank.
-/
namespace Rule30.LampStop.Bank.Dual
open TrackSpool
open TrackSpool.Duo (Action advance)
open TrackSpool.Duo.Twins
open DoubleRelay.Bobbin Track
open Weave.Counter (Program)
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 2000000

def toggle : Action := ⟨true,fun _ => false⟩
def load (h : Bool) : Action := if h then toggle else TwinGate.copy
def add (h keep : Bool) : Action := if keep || !h then TwinGate.copy else idle
def block (d keep : Bool) (a : Twin.Token) :=
  let h := Twin.hit d a
  [load h,add h keep]
def front (d keep : Bool) (u : Twin.Bank) := u.flatMap (block d keep)

theorem token (d keep : Bool) (a : Twin.Token) (q : Quad.Q) :
    scan q (block d keep a)=advance (Pair.firstGate d keep a) q := by
  rcases q with ⟨b,c⟩
  dsimp only [block,Pair.firstGate]
  cases Twin.hit d a <;> cases keep <;> cases b <;> cases c <;> rfl

theorem equivalent (d keep : Bool) (u : Twin.Bank) (q : Quad.Q) :
    scan q (front d keep u)=scan q (Pair.front d keep u) := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih =>
    rw [front,List.flatMap_cons,join,token,←front,ih]
    rfl

theorem length (d keep : Bool) (u : Twin.Bank) : (front d keep u).length=2*u.length := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [front,List.flatMap_cons,List.length_append,←front,ih,List.length_cons]
    rw [show (block d keep a).length=2 from rfl];omega

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n)) (q : Fin n)
  (u v : Twin.Bank)

def keep (q : Fin n) := Pair.down p q && Pair.same p q false
def tail (q : Fin n) (v : Twin.Bank) :=
  Pair.flip (Pair.down p q) (Pair.same p q) ::
    Pair.back (Twin.axis (p q)) (Pair.same p q) v
def slots := front (Twin.axis (p q)) (keep p q) u ++ tail p q v
def count := 2*u.length+1+v.length
def board := Bank.board zero (slots p q u v) (Pair.stop p q)
def Ready (x : Row) := ∀i<cut (count u v),x i=board p q u v i

theorem width : (slots p q u v).length=count u v := by
  rw [slots,List.length_append,length]
  simp [tail,Pair.back,count]
  omega

theorem installed : Ready p q u v (board p q u v) := fun _ _ => rfl

theorem exterior :
    (∃j,HiddenTile.Restart.Past (board p q u v) j) ∧
    ∀i,cut (count u v)≤i → board p q u v i=false := by
  obtain ⟨a,b⟩ := fixed zero (slots p q u v) (Pair.stop p q)
  rw [width] at b
  exact ⟨⟨_,a⟩,b⟩

variable {u v} {x : Row}

theorem outcome (a : Twin.Fit s u) (b : Twin.Fit s v) (l : ¬Two.stopped p s) :
    scan zero (slots p s.pc u v)=Pair.pairValue p s := by
  rw [slots,join,equivalent,←join]
  exact Pair.run p s a b l

theorem result (d : Ready p s.pc u v x) (a : Twin.Fit s u) (b : Twin.Fit s v)
    (l : ¬Two.stopped p s) :
    let m := count u v
    Pair.read x m=Pair.pairValue p s ∧
    Pair.after p s.pc (Pair.read x m)=(Two.step p (Two.step p s)).pc ∧
    (∀t,detector.fires (run x t) ↔
      t=date m ∧ Two.stopped p (Two.step p (Two.step p s))) := by
  have f := openFires (x:=x) zero (slots p s.pc u v) (Pair.stop p s.pc)
    (by rw [width];exact d)
  have k := openRead (x:=x) zero (slots p s.pc u v) [] (Pair.stop p s.pc)
    (by rw [List.append_nil,width];exact d)
  rw [List.append_nil,List.length_nil,width,outcome p s a b l] at k
  refine ⟨k,?_,?_⟩
  · dsimp only [Pair.read]
    rw [k,Pair.destination]
  intro t
  rw [f,width,outcome p s a b l,Pair.halted]

end Rule30.LampStop.Bank.Dual
