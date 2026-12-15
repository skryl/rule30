import Rule30.TwoFiveWrittenSite

/-! A live low bit alternates on every subtraction. Both high and
wrap stay zero for all time. Editing just the written low bit on
one return changes every subsequent debit and all future packets. -/
namespace Rule30.Two.Feedback.Five.Written.Pass
open Recurrent
open Rotor.Front.Pulse (eventuallyRepeats)

def signal (q : Bool) : State := if q then 4 else 0
def test (s : State) := decide (s=4)
def active (u : Pass) := u.number.hi=1 ∧ u.number.lo=0 ∧ u.select=test

def relay (count k : Nat) := tuned ⟨count,k,0,1,Nat.pow_pos (by decide)⟩ test

theorem relay_active (n k : Nat) : (relay n k).active := ⟨rfl,rfl,rfl⟩

theorem relay_duration (n k : Nat) (room : 8*k≤461+12928*n) :
    (relay n k).period=6621+142208*n := by
  change 6621+142208*max n ((8*k-461+12927)/12928)=_
  rw [Nat.max_eq_left (by omega)]

theorem read (q : Bool) : (Five.packet (signal q)).testBit 7=q ∧ test (signal q)=q := by
  cases q <;> decide

theorem source_active {p : Pass} (a : p.active) (q : Bool) :
    p.source (signal q)=(!q) := by
  rw [source,Operand.carry,a.2.2,(read q).2,a.2.1];simp

theorem next_active {p : Pass} (a : p.active) (q : Bool) :
    p.next (signal q)=signal (!q) := by
  change Packet.result p.number.hi (p.source (signal q))=_
  rw [a.1,source_active a]
  cases q <;> decide

variable {p : Stream} {i : Nat} {x : Row} {q : Bool}

def phase (q : Bool) : Nat → Bool
  | 0 => q
  | n+1 => !phase q n

theorem phase_flip (q : Bool) (n : Nat) : phase (!q) n=(!phase q n) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [phase,phase,ih]

structure Witness (u : Pass) (x : Row) (q : Bool) : Prop where
  trace : u.Trace x (signal q)
  site : x 7=q
  trigger : u.launch x 0=q
  balance : Stationary.value u.number.debit (u.launch x)+(!q).toNat=4^(u.number.k+2)
  borrow : u.cut x 18=false
  high : u.cut x 21=false
  low : u.cut x 24=q

theorem observe (h : Ready p i x (signal q)) (a : (p i).active) :
    Witness (p i) x q ∧ Ready p (i+1) (run x (p i).period) (signal (!q)) := by
  obtain ⟨f,l⟩ := h.step
  rw [next_active a] at l
  have b : (p i).launch x 0=q := by rw [f.trigger,f.command,a.2.2,(read q).2]
  obtain ⟨o,j,k,_⟩ := sites h.prepared a.1
  rw [source_active a,Bool.not_not] at k
  refine ⟨⟨f,(h.2 7 (by decide)).symm.trans (read q).1,b,?_,o,j,k⟩,l⟩
  have v := Stationary.write f.written.arithmetic
  have t : (p i).number.debit.tile.exit ((p i).launch x) 0=false := by
    change (p i).number.returnRow _ 0=_
    rw [address,Rotor.Front.shift,Int.zero_add,o]
  rw [t,b,Bool.toNat_false,Nat.mul_zero,Nat.add_zero] at v
  change _=(p i).number.packed at v
  rw [Operand.packed,a.1,a.2.1,show (1:Fin 4).val=1 by rfl,Nat.mul_one,Nat.zero_add] at v
  exact v

theorem override_low (h : Ready p i x (signal q)) (a : (p i).active) :
    Ready p (i+1) (run (toggle ((p i).cut x) 24) 39) (signal q) := by
  have z := sensitive h.prepared a.1
  rw [source_active a,Bool.not_not,show Packet.result 1 q=signal q by cases q <;> decide] at z
  exact z

def elapsed (p : Stream) (i k : Nat) := time p (i+k)-time p i

theorem ongoing (h : Ready p i x (signal q)) (a : ∀ j, (p j).active) (k : Nat) :
    let z := run x (elapsed p i k)
    Ready p (i+k) z (signal (phase q k)) ∧ Witness (p (i+k)) z (phase q k) := by
  have live (n : Nat) : Ready p (i+n) (run x (elapsed p i n)) (signal (phase q n)) := by
    induction n with
    | zero => simpa [elapsed,phase,run] using h
    | succ n ih =>
      have l := later p i n
      have e : elapsed p i (n+1)=elapsed p i n+(p (i+n)).period := by
        rw [elapsed,elapsed,←Nat.add_assoc,time]
        omega
      rw [e,Rule30.run_add,←Nat.add_assoc,phase]
      exact (observe ih (a _)).2
  exact ⟨live k,(observe (live k) (a _)).1⟩

private theorem different {a b : Bool} (q : Bool) (u : a=(!q)) (v : b=q) : a≠b := by
  rw [u,v];cases q <;> decide

private theorem unequal (q : Bool) {a b m : Nat}
    (h : a+(!(!q)).toNat=m) (g : b+(!q).toNat=m) : a≠b := by
  cases q <;> simp at h g <;> omega

theorem lasting (h : Ready p i x (signal q)) (a : ∀ j, (p j).active) (k : Nat) :
    let u := p (i+1+k)
    let y := run (run x (p i).period) (elapsed p (i+1) k)
    let z := run (run (toggle ((p i).cut x) 24) 39) (elapsed p (i+1) k)
    Witness u y (!phase q k) ∧ Witness u z (phase q k) ∧ y 7≠z 7 ∧
      Stationary.value u.number.debit (u.launch y)≠Stationary.value u.number.debit (u.launch z) := by
  have f := (ongoing (observe h (a _)).2 a k).2
  rw [phase_flip] at f
  have g := (ongoing (override_low h (a _)) a k).2
  exact ⟨f,g,different _ f.site g.site,unequal _ f.balance g.balance⟩

theorem constant (count k : Nat) (q : Bool) :
    let p : Stream := fun _ => relay count k
    eventuallyRepeats (input p (signal q)) ∧
    ∀ i, Witness (relay count k) (run (input p (signal q)) ((relay count k).period*i)) (phase q i) := by
  let p : Stream := fun _ => relay count k
  refine ⟨periodic p _ 0 1 (by decide) (fun _ _ => rfl),?_⟩
  intro i
  have c : elapsed p 0 i=(relay count k).period*i := by
    simp only [elapsed,Nat.zero_add,time,Nat.sub_zero]
    induction i with
    | zero => rfl
    | succ i ih => rw [time,ih,Nat.mul_succ]
  have z := (ongoing (start p (signal q)) (fun _ => relay_active _ _) i).2
  rwa [c] at z

end Rule30.Two.Feedback.Five.Written.Pass
