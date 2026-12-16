import Rule30.DoubleRelayBobbinTrackPostFlashBankDock
import Rule30.CompassQueueFlareReelSource

/-! One OR gate per source pair followed by an inversion. The same
exit and the same all-tick alarm work at every width. The installer
supplies only the operands, modes and a fixed zero packet. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
open Penta.Splice
open Two.Feedback.Five (Held packet)
set_option Elab.async false

abbrev Bits := List Bool
def feed (v : Bits) : Program := v.map fun b => (true,b)
def script (v : Bits) := feed v ++ [(false,false)]
def initial (v : Bits) : Row := fun j =>
  if j<0 then load (script v) exitRow j else (packet (state false)).testBit j.toNat

def date (n : Nat) := 65*(n+1)+15
def mouth (n : Nat) := Pin.place (date n)
def east (n : Nat) : Int := mouth n + 4 + 27*↑(n+1:Nat)
def row (v : Bits) := Beam.east (initial v) (east v.length)
def deadline (n : Nat) := Pin.due (date n)

theorem ready (v : Bits) :
    Held (initial v) (load (script v) exitRow) (state false) := by
  refine ⟨fun _ l => if_pos l,?_⟩
  intro i l
  rw [initial,if_neg (by omega),show ((0:Int)+↑i).toNat=i by omega]

theorem append (v w : Bits) : script (v++w)=feed v++script w := by
  simp [script,feed]

theorem compute (v : Bits) (d : Bool) :
    stateAt (feed v) d=(v.contains true || d) := by
  induction v generalizing d with
  | nil => rfl
  | cons b v ih =>
    change stateAt (feed v) (b || d)=_
    rw [ih,List.contains_cons]
    cases b <;> cases d <;> cases v.contains true <;> rfl

theorem stock (v w : Bits) :
    Held (walk (initial (v++w)) v.length)
      (load (script w) exitRow) (state (v.contains true)) := by
  have a := ready (v++w)
  rw [append] at a
  have g := chain (u:=feed v) (v:=script w) a
  rw [compute,Bool.or_false,show (feed v).length=v.length by simp [feed]] at g
  exact g

theorem finalPacket (v : Bits) :
    Held (walk (initial v) (v.length+1)) exitRow (state (!v.contains true)) := by
  have a := stock v []
  rw [List.append_nil] at a
  have t : walk (initial v) (v.length+1)=turn (walk (initial v) v.length) := by
    funext j
    rw [turn,position,walk]
    congr 1 <;> omega
  rw [t]
  exact (show Held (turn (walk (initial v) v.length)) exitRow
    (state (op false false (v.contains true))) from output (b:=false) (p:=false) a)


private theorem atMouth (v : Bits) :
    let n := v.length
    (∀j<mouth n, run (row v) (date n) j=Pin.template (mouth n) j) ∧
    run (row v) (date n) (mouth n)=(!v.contains true) := by
  have g := terminal (finalPacket v)
  have r (j : Int) :
      run (row v) (date v.length) j=
        run (walk (initial v) (v.length+1)) 15 (j-mouth v.length-4) := by
    rw [row,Beam.translate,position]
    congr 1
    unfold east
    omega
  refine ⟨fun j l => ?_,?_⟩
  · rw [r,g.1 _ (by omega),Pin.template,Pin.template]
    split
    · rw [if_pos (by omega)]
      congr 1
      omega
    rw [if_neg (by omega)]
    congr 2
    omega
  rw [r,Int.sub_self]
  exact g.2

theorem aperture (v : Bits) :
    Pin.Port (run (row v) (date v.length)) (mouth v.length) ∧
    run (row v) (date v.length) (mouth v.length)=(!v.contains true) := by
  obtain ⟨h,r⟩ := atMouth v
  refine ⟨⟨?_,?_⟩,r⟩
  · intro j l
    rw [h _ (by omega),Pin.template,if_pos l]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases w : i<9
  · rw [Center.word_bit _ _ w,h _ (by omega),Pin.template,
      if_neg (by omega),show (mouth v.length-9+↑i-(mouth v.length-9)).toNat=i by omega]
  have p := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_gt w)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Center.Reverse.short ..) p),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : 246<2^9) p)]

theorem fits (n : Nat) : Pin.Fits (date n) (mouth n) := Pin.ready _

theorem signal (v : Bits) : Column.detects (row v) ↔ true ∉ v := by
  rw [Pin.alarm (fits _) (aperture v).1,(aperture v).2]
  simp

theorem physical (v : Bits) :
    Column.detects (row v) ↔ Halts CTS.next CTS.halted (CTS.initial Reel.program (Reel.input v)) :=
  (signal v).trans (Reel.halts v).symm

theorem clocks (v : Bits) :
    (true ∉ v → Column.initialPair (row v) (deadline v.length-1) ∧
      Column.Heartbeat.breaks (row v) (deadline v.length)) ∧
    (true ∈ v → Column.Heartbeat.intact (row v)) := by
  have h := aperture v
  constructor
  · intro e
    have u := Pin.arrival (fits _) h.1 (by rw [h.2];simp [e])
    rw [deadline,Pin.due,Nat.sub_sub]
    exact u
  intro e
  apply Pin.clock (fits _) h.1
  rw [h.2]
  simp [e]

theorem prior (v : Bits) (j : Int) (l : j<13) : row v j=bit (38+j) := by
  have g := (fits _).exterior (aperture v).1 (Nat.zero_le _) j l
  rwa [run,show (51:Int)+39*↑(0:Nat)+(j-13)=38+j by omega] at g

theorem blank (v : Bits) (j : Int) (l : j≥east v.length+8) : row v j=false := by
  rw [row,Beam.east,initial,if_neg (by omega)]
  exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
    (show packet (state false)<2^8 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega)))

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
