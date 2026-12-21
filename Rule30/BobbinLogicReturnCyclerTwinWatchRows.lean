import Rule30.BobbinLogicReturnCyclerTwinWatch

/-! During a returning period, every row is a fixed prefix, a
repeated block and a fixed suffix. The finite check includes
successive rows and any number of inserted blocks. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
open Action (act below rep)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

theorem atSweep {p q : Digit} {s w : Tape}
    (a : p::act w s=s++[q]) {i : Nat} (e : i≤s.length) :
    (turns ⟨p,w⟩ i).ones=below w (s.take i) := by
  induction i generalizing s w p with
  | zero => rfl
  | succ i ih =>
    cases s with
    | nil => contradiction
    | cons r s =>
      rw [List.cons_append,List.cons.injEq] at a
      obtain ⟨rfl,a⟩ := a
      rw [List.take_succ_cons,Nat.add_comm i 1,turns.add,below]
      exact ih a (Nat.le_of_succ_le_succ e)

theorem firstPhases (w s : Tape) (i : Nat) : act w (s.take i)=(act w s).take i := by
  induction i generalizing s w with
  | zero => rfl
  | succ i ih =>
    cases s with
    | nil => rfl
    | cons p s => rw [List.take_succ_cons,act,act,List.take_succ_cons,ih]

def start (i : Nat) := i==2 || i==3
def inside (i : Nat) := i==0 || i==1

theorem pieces (i : Fin 7) :
    Clean (start i.val) (below prefixWord (low.take i.val)) (inside i.val) ∧
    Clean (inside i.val) (below loop (rest.take i.val)) (inside i.val) ∧
    Clean (inside i.val) (below tail (rest.take i.val)) (start (i.val+1)) := by
  rw [←Front.result.eq,←Front.result.eq,←Front.result.eq]
  decide +revert +kernel

theorem regular (n i : Nat) (e : i<7) :
    Clean (start i) (turns ⟨4,bare n⟩ i).ones (start (i+1)) := by
  have k : 4::act (bare n) low=low++[4] := by rw [(play n).1];rfl
  have f : act prefixWord (low.take i)=rest.take i := by rw [firstPhases,enters.1]
  have b : act loop (rest.take i)=rest.take i := by rw [firstPhases,one.1]
  have z := Scale.copies ⟨b,rfl⟩ (25*n)
  rw [atSweep k (show i≤low.length from Nat.le_of_lt e),bare,bank,unit,←rep.mul,
    Action.below.product,Action.below.product,Action.append,f,z.1,z.2]
  obtain ⟨u,v,t⟩ := pieces ⟨i,e⟩
  exact (u.join (v.many _)).join t

theorem endClean (n : Nat) (b : Bool) : Clean b (count n++tail) false := by
  induction n generalizing b with
  | zero => cases b <;> decide +kernel
  | succ n ih =>
    rw [count,rep,List.append_assoc]
    exact (show Clean b pulse false by cases b <;> decide +kernel).join (ih false)

theorem initialRow (n y : Nat) : Clean false (frame n y) false := by
  have a : Clean false prefixWord true := by decide +kernel
  have u : Clean true loop true := by decide +kernel
  rw [frame,List.append_assoc]
  exact (a.join ((u.many 25).many n)).join (endClean y true)

theorem every (n y i : Nat) (e : i<7) :
    Clean (start i) (turns ⟨4,frame n (5*y)⟩ i).ones (start (i+1)) := by
  cases i with
  | zero => exact initialRow _ _
  | succ i =>
    have t : turn ⟨4,frame n (5*y)⟩=turn ⟨4,bare n⟩ := (omitted n y).every 4
    have d : turns ⟨4,frame n (5*y)⟩ (i+1)=turns ⟨4,bare n⟩ (i+1) := by
      rw [Nat.add_comm i 1,turns.add,turns.add]
      exact congrArg (fun w => turns w i) t
    rw [d]
    exact regular _ _ e

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Duo.Wave.Watch
