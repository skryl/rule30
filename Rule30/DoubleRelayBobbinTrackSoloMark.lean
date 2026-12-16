import Rule30.DoubleRelayBobbinTrackSoloRun

/-! The singleton marker and the exact moving opening date are both available from the same register. No earlier or later opening is accepted. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open Queue.Diagonal (Column column)
set_option Elab.async false

open Retry.Sparse

/-- A literal eight-octal-digit test on the high part of the integer. -/
def lit (f : End.Code) (z : Nat) : Bool :=
  complete f z && decide (Single.address z%8=0) &&
    decide (z / 2^(3*Single.address z) = 9586982)

variable {p : CTS.Program} {f : End.Code} {n z g t : Nat} {w P v : Word}

theorem marker (a : f.accept w) (h : Valid p w n z) :
    lit f z=true ↔ w.length≤n ∧ n%8=0 ∧ Retry.tape p w n=Origin.singleton := by
  simp only [lit,Bool.and_eq_true,h.boundary a,decide_eq_true_eq,h.count]
  have u : Queue.body Origin.singleton=9586982 := by decide
  constructor
  · rintro ⟨⟨l,b⟩,r⟩
    rw [(h.current l).2,←u] at r
    exact ⟨l,b,by rw [←Span.Binary.restored (Retry.tape p w n),r,Span.Binary.restored]⟩
  rintro ⟨l,b,e⟩
  exact ⟨⟨l,b⟩,by rw [(h.current l).2,e,u]⟩

theorem date_eq (l : w.length≤n) (h : Valid p w n z)
    (o : Contact.Open p.size (Queue.data p).length ((Queue.code p).row w) n t) :
    (Queue.panel p).P*z=t := by
  rw [(h.current l).1]
  change (Queue.panel p).P*(Retry.elapsed p w n/(Queue.panel p).P)=t
  rw [Nat.mul_div_cancel' (Single.divisible p w n)]
  exact Nat.add_right_cancel ((Retry.timing p w n).2.trans o.full.2.2.2.symm)

local notation "A" => Latch.table P
local notation "W" => Weave.input v
local notation "D" => List.length (Queue.data A)
local notation "X" => Encoding.row (Queue.code A) W

theorem precise (l : 1<v.length) (a : f.accept W) (h : Valid A W n z) :
    lit f z=true ∧ (Queue.panel A).P*z=t ↔ Latch.Sensor.event P v n t := by
  rw [marker a h]
  constructor
  · rintro ⟨⟨b,c,e⟩,r⟩
    obtain ⟨u,o,i⟩ := (Contact.matchWord_iff (p:=A) (w:=W) (n:=n)
      Origin.singleton (by decide)).mpr e
    rw [←r,date_eq b h o]
    exact ⟨c,o,i⟩
  intro d
  have b := Locator.Probe.consumed l d
  have o : Contact.Open (A).size D X n t := d.2.1
  exact ⟨⟨b,d.1,(o.inspect _).mp d.2.2⟩,date_eq b h o⟩

/-- A strict lead in ordinary ticks, counting the final sample that
checks the measured command. The moving sensor has its own nine tests. -/
theorem margin (l : 1<v.length) (e : Latch.Sensor.event P v n t)
    (u : g≤(Queue.panel A).P) :
    2396745*date A g n<t := by
  have b := Locator.Probe.consumed l e
  have d := Origin.date_iff.mp (Origin.current (p:=A) (w:=W) e rfl).1
  have z := (bound A g n).2
  have k := Nat.mul_le_mul_left (Queue.panel A).P (Queue.range 0 W).2
  have m := Nat.mul_le_mul_left (Queue.panel A).P
    (Nat.pow_le_pow_right (show 0<2 by decide) (show Queue.limit 0 W≤3*n by
      rw [Queue.limit];omega))
  have r : 8≤n := by rw [Weave.length] at b;omega
  have y := Nat.mul_le_mul_left (Queue.panel A).P
    (Nat.pow_le_pow_right (show 0<2 by decide) (show 24≤3*n by omega))
  rw [show (2:Nat)^24=16777216 by decide] at y
  rw [Nat.pow_succ,←Nat.mul_assoc (Queue.panel A).P] at z
  rw [Queue.stamp,Origin.age,show Queue.body Origin.singleton+1=9586983 by decide,
    ←Nat.mul_assoc,←show (2:Nat)^3=8 by decide,←Nat.pow_mul] at d
  omega

end Rule30.DoubleRelay.Bobbin.Track.Solo
