import Rule30.CompassBellApertureSevenSoundPortEscortTable
import Rule30.WatchHeadCanalFrontierLimit
import Rule30.Locality

/-!
A 56-site guard lies strictly between the sender and the receiver.
The original bit travels west through a complete 41-site crossing,
regenerating the 16-bit packet after 129 ticks. Changing only the
sender leaves the first 129 transitions of the receiver intact
and suppresses the loss of its next return.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry
open Canal (Lower hit)

def Guard (x : Row) (q : Int) := Packet.Has x (q-57+1) 56 0x15b6b43a3761b3

structure Strip (x : Row) (q : Int) : Prop where
  guard : Guard x q
  lower : ∀i≤171,x (q-16-↑(i:Nat))=Canal.ground 11 i

def Heard (x : Row) (q : Int) :=
  Guard x q ∧ (∀t≤129,run x t (q-57)=Canal.clock (12+t)) ∧ hit (run x 129) (q-57)

def Signal (x : Row) (q : Int) (D : Nat) :=
  Heard x q ∧ ∀t≤D,run x t (q-57)=drive t

variable {x : Row} {q : Int}

theorem shutTip (g : Guard x q) (z : x q=true)
    (u : ∀t≤129,run x t (q-57)=Canal.clock (12+t)) :
    run x 129 (q-57+1)=false := by
  have r : shut.holds x (q-57) := by
    refine ⟨34,by decide,?_⟩
    intro i l
    change i<57 at l
    by_cases h : i=56
    · subst i
      rw [show q-57+1+↑(56:Nat)=q by omega,z]
      decide +kernel
    change (0x115b6b43a3761b3:Nat).testBit i=_
    rw [←g i (by omega)]
    exact (show ∀k : Fin 56, (0x115b6b43a3761b3:Nat).testBit k.val=
      (0x15b6b43a3761b3:Nat).testBit k.val by decide +kernel) ⟨i,by omega⟩
  have d := checked r shutCheck (by
    rw [shutSize]
    intro s l
    rw [u s (by omega),Nat.zero_add,drive,if_pos (by omega)])
  rw [shutSize] at d
  have e := d 0 (by decide)
  rw [Int.natCast_zero,Int.add_zero] at e
  exact e.symm

theorem necessary (h : Heard x q) : x q=false :=
  Bool.eq_false_iff.mpr (fun z => Bool.false_ne_true ((shutTip h.1 z h.2.1).symm.trans h.2.2.2))

theorem Guard.live (g : Guard x q) (z : x q=false) :
    Packet.Has x (q-16+1) 16 0xadb := by
  intro i l
  by_cases h : i=15
  · subst i
    rw [show q-16+1+↑(15:Nat)=q by omega,z]
    decide
  rw [show q-16+1+↑i=q-57+1+↑(41+i:Nat) by omega,←g (41+i) (by omega)]
  exact (show ∀k : Fin 15,(0xadb:Nat).testBit k.val=
    (0x15b6b43a3761b3:Nat).testBit (41+k.val) by decide +kernel) ⟨i,by omega⟩

private def fill (x : Row) (q : Int) : Row := fun a =>
  if a≤q-16 then Canal.ground 11 (q-16-a).toNat else x a

private theorem full (x : Row) (q : Int) : Lower (fill x q) (q-16) 11 := by
  intro i
  rw [fill,if_pos (by omega),show (q-16-(q-16-↑i)).toNat=i by omega]

private theorem cone (h : Strip x q) (t : Nat) (i : Int) (l : q-187+↑t≤i) :
    run x t i=run (fill x q) t i := by
  apply light_cone
  intro j a _
  by_cases u : j≤q-16
  · rw [fill,if_pos u,←h.lower _ (by omega)]
    congr 1
    omega
  rw [fill,if_neg u]

theorem Strip.start (h : Strip x q) :
    (∀t≤129,run x t (q-57)=Canal.clock (12+t)) ∧
    (∀t<129,¬hit (run x t) (q-57)) ∧ run x 129 (q-57-1)=true := by
  have g := Canal.Frontier.transit (full x q)
  rw [show q-16-41=q-57 by omega] at g
  refine ⟨?_,?_,?_⟩
  · intro t l
    rw [cone h t _ (by omega)]
    rcases Nat.lt_or_eq_of_le l with u|rfl
    · exact (g.1.1 _ u).1.current
    exact g.1.2.current
  · intro t l
    rw [hit,cone h t _ (by omega),cone h t (q-57+1) (by omega)]
    exact (g.1.1 _ l).2
  rw [cone h _ _ (by omega),show q-57-1=q-57-↑(1:Nat) by omega,g.2]
  decide +kernel

theorem Strip.packet (h : Strip x q) (z : x q=false) :
    Packet.Has (run x 129) (q-57+1) 16 0xadb := by
  have p : Canal.Pulse (fill x q) (q-16) := by
    refine ⟨full _ _,?_⟩
    intro i l
    rw [fill,if_neg (by omega)]
    exact h.guard.live z i l
  have g := p.transfer.2.2
  rw [show q-16-41=q-57 by omega] at g
  intro i l
  rw [cone h _ _ (by omega)]
  exact g i l

theorem Strip.due (h : Strip x q) :
    run x 129 (q-57+1)=(!x q) ∧ run x 130 (q-57)=x q := by
  have g := h.start
  have f : run x 129 (q-57+1)=(!x q) := by
    cases e : x q with
    | true => exact shutTip h.guard e g.1
    | false =>
      have d := h.packet e 0 (by decide)
      rw [Int.natCast_zero,Int.add_zero] at d
      exact d.symm
  refine ⟨f,?_⟩
  rw [show 130=129+1 by decide,run,step,g.2.2,g.1 _ (by decide),f]
  cases x q <;> decide

theorem Strip.detect (h : Strip x q) : Heard x q ↔ x q=false := by
  refine ⟨necessary,fun z => ⟨h.guard,h.start.1,?_,?_⟩⟩
  · rw [h.start.1 _ (by decide)]; decide
  rw [h.due.1,z];rfl

theorem Strip.first (h : Strip x q) (z : x q=false) :
    Canal.First x (q-57) 129 ∧ run x 130 (q-57)≠Canal.clock (12+130) := by
  refine ⟨⟨(h.detect.mpr z).2.2,h.start.2.1⟩,?_⟩
  rw [h.due.2,z];decide

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort
