import Rule30.ForwardLoomBraidBell110EastAperture

namespace Rule30.ForwardLoom.Braid.Bell110Dock.East
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)

open Plan.Packed (join bit ones pack pack_bit pack_lt)
open Rotor.Front.Pair.Compass (stock)
open Trio (laneRun flat free)

variable {x : Row} {r i s v n j : Nat}

/-- A ten-tick glider leg with eleven guaranteed cells. -/
theorem legPattern : ∀k : Fin 11,
    (if (-8226:Int)+k.val= -8217 then false else stock (99+9040) (-8226+k.val))=
      (1130:Nat).testBit k.val := by decide +kernel

theorem Live.leg (h : Live x true) : Has (run x 10045) (-4) 11 1130 := by
  have p : Holly.Home.Trigger (extension (active x)) 1 := h.round.launch.full
  have a := (p.begins.right 869).1
  intro k l
  have e := Ivy.reached a (-8226+↑k) (by change _≤ -8216;omega)
  rw [←Ruler.add] at e
  change Ruler.frame (extension (active x)) 9040 (-8226+↑k)=
    (if (-8226:Int)+k= -8217 then false else stock (99+9040) (-8226+k)) at e
  rw [←extended _ _ _ (by omega),Ruler.frame,active,view_run,←run_add,view,
    show (-818:Int)+(-8226+↑k+↑(9040:Nat))= -4+↑k by omega] at e
  exact (legPattern ⟨k,l⟩).symm.trans e.symm

theorem cellAt (r i j : Nat) : (cell r i).testBit j=bit 256 r i j := by
  rw [cell,Nat.testBit_shiftRight];rfl

theorem seenAt (l : j<256) (h : ∀k,k<n → bit 256 r (i+k) j=s.testBit k) :
    (seen r i s n).testBit j=true := by
  induction n with
  | zero => simp [seen,l]
  | succ n ih =>
    rw [seen,Nat.testBit_and,ih (fun k b => h k (by omega)),Nat.testBit_xor,cellAt,h _ (by omega)]
    cases z : s.testBit n <;> simp [l]

theorem accepts (l : j<256) (a : v<128) (key : Key)
    (g : ∀k,k<width key →
      bit 256 (line v (date key)) (place key+k) j=(symbol key).testBit k) :
    mux (bit 256 (line v 10) 2 j) (bit 256 (line v 10) 3 j) (bit 256 (line v 10) 4 j)=true := by
  have c := covers ⟨v,a⟩ key
  rw [checkSignal,agree,beq_iff_eq] at c
  have b := congrArg (fun y : Nat => y.testBit j) c
  dsimp only at b
  rw [Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,seenAt l g,
    accept,Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,Nat.testBit_xor,cellAt,cellAt,cellAt] at b
  cases z : bit 256 (line v 10) 3 j <;> simp [l,z,mux] at b ⊢ <;> exact b

def extendedWord (j v : Nat) := join 1 11 1130 (join 1 8 j v)

theorem packLeg (h : Has x (-4) 11 1130) :
    ∃j v : Nat,j<256 ∧ v<128 ∧ Has x (-4) 26 (extendedWord j v) := by
  let a := fun i : Nat => x (7+↑i)
  let b := fun i : Nat => x (15+↑i)
  have m : Has x 7 8 (pack a 8) := by intro i l;simp [pack_bit,l,a]
  have q : Has x 15 7 (pack b 7) := by intro i l;simp [pack_bit,l,b]
  exact ⟨pack a 8,pack b 7,pack_lt _ _,pack_lt _ _,h.append (m.append q)⟩

theorem parallel (l : j<256) (v : Nat) (t : Nat) :
    Trio.Match 256 (line v t) j (Packet.evolve (extendedWord j v) t) (26-2*t) :=
  Trio.after (Trio.append l (Trio.broadcast l (n:=11) (x:=1130))
    (Trio.append l (Trio.choices l (k:=8)) (Trio.broadcast l (x:=v) (n:=7)))) t

end Rule30.ForwardLoom.Braid.Bell110Dock.East
