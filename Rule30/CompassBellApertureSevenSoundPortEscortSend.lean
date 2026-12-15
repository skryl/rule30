import Rule30.CompassBellApertureSevenSoundPortEscortVeto

/-!
The writer, the appendant of the terminal one, the thirteen raw
pop steps through which the new bit is stored and the actual
receiving oscillator are all on one orbit.
-/
namespace Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock)
open Tide (address crest pivot spot)
open Tide.Source (writer fetch)
open Pulse (Word)

def lead := Tide.Source.rest true++[false]

structure Delivery (p : Plan.Target) (w : Word) (c : Clock) (i : Nat) : Prop where
  loader : fetch c (Tide.Source.rules p w) (Tide.Source.age p w (writer p)) (writer p)=
    Tide.Source.serial w
  sends : fetch c (Tide.Source.rules p w) (Tide.Source.age p w (Tide.Source.written p i-1)) (Tide.Source.written p i-1)=
    Tide.Source.flag
  fresh : Tide.Source.tape p w (Tide.Source.written p i)=lead++true::crest.tail
  reach : Tide.Source.written p i+13=Tide.command (index p i)
  route : Report c (Tide.Source.rules p w) (index p i) (age p w (index p i))
  pulse :
    let j := index p i
    let m := age p w j
    Crossing (run c.x (c.P*m)) (spot c j m)
  response :
    let j := index p i
    let m := age p w j
    Decision (run c.x (c.P*m)) (spot c j m) (duration c j+1) true
  vetoed :
    let j := index p i
    let m := age p w j
    let t := c.P*Tide.Source.age p w (Tide.Source.written p i)
    t<c.P*m ∧ ¬Heard (run (Chorus.edited c (5*j) t) (c.P*m-t)) (spot c j m)

variable {p : Plan.Target} {w : Word} {i n : Nat} {c : Clock}

theorem Solo.deliver (h : Solo p w i) (g : installed p w c) (a : Equipped c (index p i)) :
    Delivery p w c i := by
  obtain ⟨_,_,post,pre⟩ := h.birth
  obtain ⟨f,s,y⟩ := h.arrival g a
  have e := Tide.Source.sendsAt g pre post
  refine ⟨(Tide.Source.loaded g).2.1,?_,?_,?_,f,send s y.1,y,?_⟩
  · rw [show Tide.Source.written p i-1=Tide.Source.offset p i+47 by unfold Tide.Source.written;omega]
    exact e.2.1
  · rw [Tide.Source.written,post,lead,List.append_assoc]
    rfl
  · unfold Tide.Source.written Tide.Source.offset Tide.command index
    omega
  have b : Tide.Source.written p i<Tide.command (index p i) := by
    unfold Tide.Source.written Tide.Source.offset Tide.command index;omega
  have t := Nat.mul_lt_mul_of_pos_left (g.earlier b (h.live _)) c.positive
  exact ⟨t,veto y.1 (Nat.le_of_lt t)⟩

theorem Delivery.fifo (d : Delivery p w c i) (g : installed p w c) (k : Nat) (u : k≤13) :
    let j := index p i
    let b := Tide.Source.written p i
    let m := Tide.Source.age p w (b+k)
    ∃y z,y.length+k=13 ∧
      c.parse (c.row m) (3*(b+k)) (y++true::z)=true ∧
      pivot c j=c.tap (Queue.limit (3*(b+k)) y+1) ∧
      ∀r a f,a.length=y.length →
        c.parse (Tide.Source.modified c j (c.P*Tide.Source.age p w b) m) r (a++true::f)=false :=
  Tide.Source.wire g d.fresh d.reach k u

theorem Delivery.ticks (d : Delivery p w c i) (g : installed p w c) :
    let j := index p i
    (c.P*age p w j)%13=(c.P*3)%13 :=
  Tide.Source.ticks p w g d.route.1

variable (p w)

theorem journey (h : halt p w) :
    ∃j,Drain.Final p w j ∧ Delivery (sender p) (input p w) (board p w) j := by
  obtain ⟨j,_,f⟩ := Drain.terminal p w h
  obtain ⟨k,e⟩ := even p w f
  refine ⟨j,f,(terminal p w f).deliver (ready p w) ?_⟩
  rw [←e]
  exact Escort.unlimited _ _ _

theorem nonhalting (h : ¬halt p w) (k : Nat)
    (s : ticket (sender p) (input p w) (board p w) (2*k) n) :
    ¬Heard (run (board p w).x ((board p w).P*n)) (spot (board p w) (2*k) n) := by
  intro a
  have f := earlier (ready p w) (Escort.unlimited _ _ _).fixed s a
  have g : (sender p).prog.size≤2*k :=
    Nat.le_of_not_gt fun l=>Tide.Source.idle _ _ l f
  obtain ⟨m,z⟩ := Nat.exists_eq_add_of_le g
  rw [z] at f
  obtain ⟨_,_,b⟩ := Tide.Source.prior _ _ m f
  exact h (accept p w b)

theorem after {j : Nat} (f : Drain.Final p w j) (k : Nat) (l : index (sender p) j<2*k) :
    let c := board p w
    let m := age (sender p) (input p w) (2*k)
    let y := run c.x (c.P*m)
    let q := spot c (2*k) m
    ticket (sender p) (input p w) c (2*k) m ∧ Crossing y q ∧
      Decision y q (duration c (2*k)) false ∧ ¬Ring y q := by
  have h := terminal p w f
  have r := h.openings (ready p w) (2*k)
  obtain ⟨s,d⟩ := h.returning (ready p w) (Escort.unlimited _ _ _) l r
  exact ⟨r,send s d.1,d,fun a=>Bool.false_ne_true (d.read.mp a)⟩

end Rule30.Watched.Control.Seven.Edge.Sound.Port.Escort.Source
