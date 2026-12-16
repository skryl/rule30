import Rule30.CopperAtlasResult
import Rule30.QueueDialKeysAddress

/-! Active-high westward flight and a final one-tick inverter.
The input cell and everything to its east are free. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
open Pulse (Word)
open Fast (Clock)
open Ruler (frame)
open Flare.Focus.Path (state live plus)
open Binary (age elapsed)
open Tower.Sentry.Canal hiding first
open Repetition
set_option maxRecDepth 4096

structure Wire where
  x : Row
  hi : Int
  clear : ∀i>hi,x i=false
  nonneg : 0≤hi
  time : Nat
  span : Nat
  pos : 0<span
  extra : Nat

namespace Wire
variable (s : Wire) (b : Bool)

def contact := s.time+s.span
def links := s.contact+1+s.extra
def hub : Int := 41*↑s.links
def tip := s.hub+31+↑s.span
def home := s.tip-↑s.time
def cut : Int := -2*↑s.span
def top : Row := fun i => if 0<i then s.x i else if i=0 then b else decide (i=s.cut)
def line : Row := fun i => if i=0 then b else Copper.plug (s.top false) s.cut s.span i
def board := Copper.place (s.line b) (-s.tip)
def seed := Edge.rewind (s.board b) (s.hi+s.tip) s.time
def report := s.contact+(72+129*s.links)

theorem safe : s.contact<s.links := by unfold links;omega
theorem positive : 0<s.home := by
  have := s.safe;unfold home tip hub contact at *;omega

theorem east (i : Int) (l : 0<i) : s.line b i=s.x i := by
  rw [line,if_neg (by omega),Copper.plug,Copper.upper _ _ _ _ _ (by unfold cut;omega),top,if_pos l]

theorem bounded (i : Int) (l : s.hi+s.tip<i) : s.board b i=false := by
  have := s.nonneg
  rw [board,Copper.place,s.east _ _ (by omega),s.clear _ (by omega)]

theorem installed : run (s.seed b) s.time=s.board b :=
  (Edge.restored (s.bounded b) s.time).1

theorem finite : Edge.Finite (s.seed b) :=
  ⟨_,(Edge.restored (s.bounded b) s.time).2 0 (Nat.zero_le _)⟩

theorem launch : Copper.Dart.Band (s.line b) (0-↑(2*s.span:Nat)) 0 b false := by
  have z : 0-↑(2*s.span:Nat)=s.cut := by unfold cut;omega
  have p : s.cut<0 := by have := s.pos;unfold cut;omega
  rw [z]
  refine ⟨?_,?_,?_⟩
  · rw [line,if_pos rfl]
  · rw [line,if_neg (by omega),Copper.plug,Copper.upper _ _ _ _ _ (by omega),top,if_neg (by omega),if_neg (by omega),
      decide_eq_true rfl];rfl
  intro i a g
  rw [line,if_neg (by omega),Copper.plug,Copper.upper _ _ _ _ _ (by omega),top,if_neg (by omega),if_neg (by omega),
    decide_eq_false (by omega)]

theorem along (t : Nat) (l : t<s.span) :
    run (s.line b) t (0-↑t)=b := (Copper.Dart.passage (s.launch b) t (by omega)).1

theorem meet :
    run (s.line b) s.span (0-↑s.span)= !b := by
  let t := s.span-1
  have p := s.pos
  obtain ⟨a,c,z⟩ := Copper.Dart.passage (s.launch b) t (by unfold t;omega)
  have e : s.span=t+1 := by unfold t;omega
  rw [show run (s.line b) s.span=Rule30.step (run (s.line b) t) by rw [e];rfl,
    Rule30.step,show (0:Int)-↑s.span-1=0-↑(2*s.span:Nat)+↑t by omega,
    show (0:Int)-↑s.span+1=0-↑t by omega,c,z _ (by omega) (by omega),a]
  cases b <;> rfl

theorem absolute (t : Nat) (i : Int) :
    run (s.seed b) (s.time+t) i=run (s.line b) t (-s.tip+i) := by
  rw [run_add,s.installed,board,Copper.translate]

theorem path (t : Nat) (l : t<s.span) :
    run (s.seed b) (s.time+t) (s.tip-↑t)=b := by
  rw [s.absolute,show -s.tip+(s.tip-↑t)=0-↑t by omega,s.along _ _ l]

theorem arrives :
    run (s.seed b) s.contact (s.hub+31)= !b := by
  rw [contact,s.absolute,show -s.tip+(s.hub+31)=0-↑s.span by unfold tip;omega,s.meet]

theorem panel : Coupler.Panel (run (s.seed b) s.contact) s.hub := by
  have g : Copper.port s.cut s.span= -s.tip+s.hub := by
    unfold Copper.port cut tip;omega
  have z : Coupler.Panel (run (s.line b) s.span) (Copper.port s.cut s.span) := by
    apply (Copper.fit (s.top false) s.cut s.span).1.free
    intro i l
    unfold Copper.port cut at l
    apply light_cone
    intro j _ hi
    rw [line,if_neg (by omega)]
  rw [g] at z
  constructor
  · intro i
    rw [contact,s.absolute,show -s.tip+(s.hub-↑i)= -s.tip+s.hub-↑i by omega]
    exact z.1 i
  intro i l
  rw [contact,s.absolute,show -s.tip+(s.hub+1+↑i)= -s.tip+s.hub+1+↑i by omega]
  exact z.2 i l

theorem source : Lower (s.seed b) 0 (4+(s.links-s.contact)) := by
  have h := Copper.rewound (s.panel b).1
  have z := Coupler.downstream h (s.links-s.contact)
  rwa [show s.hub-41*↑s.contact-41*↑(s.links-s.contact:Nat)=0 by
        have := s.safe;unfold hub;omega] at z

end Wire
end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Collision
