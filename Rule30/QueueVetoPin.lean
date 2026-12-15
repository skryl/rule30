import Rule30.QueueVetoPath

/-! Both branches consume the corresponding generated bit on the same
address and retain exactly the same survivor. -/
namespace Rule30.QueueVeto
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (initial next Config)
open Siren (after)
open Plan (Target)


open Ruler (frame)

def pin (r s : Nat) := 3*count r s
def rest : Word := false::false::false::Siren.encode live

structure Read (r s : Nat) (b : Bool) (t : Nat) : Prop where
  event : Siren.At p (tape r s b) (count r s) t
  row : frame (movie r s b) t=Queue.install prog (pin r s) (b::rest)
  time : age r s b+t=(Queue.panel prog).P*Queue.launch (pin r s) (b::rest)

theorem visits (r s : Nat) (b : Bool) : ∃ t, Read r s b t := by
  have z := head r s b
  obtain ⟨t,k⟩ := Siren.complete (Siren.ready p (tape r s b))
    (m:=count r s) (by rw [z];exact List.cons_ne_nil _ _)
  have visit := k
  have a : movie r s b=Queue.install prog 0 (Siren.encode (tape r s b)) :=
    Queue.encoded prog _
  change Siren.Visit prog (movie r s b) (count r s) t at k
  rw [a] at k
  have g : (Siren.start p (tape r s b)).phase=Queue.phase prog 0 := by
    apply Fin.ext
    simp [Siren.start,initial,Queue.phase]
  have e := located _ 0 _ _ g k
  rw [z,Nat.zero_add,Queue.formula,Nat.pow_zero,Nat.one_mul] at e
  refine ⟨t,visit,?_,e.2⟩
  rw [a]
  exact e.1

def wait (r s : Nat) (b : Bool) := (Queue.panel prog).P*Queue.skip (pin r s) b

theorem pop {r s t : Nat} {b : Bool} (h : Read r s b t) :
    frame (movie r s b) (t+wait r s b)=Queue.install prog (pin r s+3) rest ∧
    age r s b+(t+wait r s b)=(Queue.panel prog).P*Queue.launch (pin r s+3) rest := by
  rw [Ruler.add,h.row,←Nat.add_assoc,h.time,wait,←Nat.mul_add,Queue.pop]
  exact ⟨(Queue.panel prog).advance ..,rfl⟩

theorem lights {r s t : Nat} (h : Read r s true t) :
    Siren.Fired p (frame (movie r s true) t) := by
  obtain ⟨u,k,g⟩ := (Siren.firstGate p (tape r s true) _ (marked r s)).1
  rw [Siren.unique (Siren.ready p _) h.event k]
  exact g

end Rule30.QueueVeto
