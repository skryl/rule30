import Rule30.DoubleTapeDispatchPanel
import Rule30.DoubleTapeCascadeRewind

/-! Synchronize 31 inverse blocks in one 4064-site exterior period.
For each date modulo 31 a chain of eight 010 peaks pins the lower
preimage. The table holds their positions in 248 bytes. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Seam
open Ruler
open Direction.Cascade (Peak)
set_option Elab.async false

def lower (a : Int) (r : Nat) := a-253-↑(4064*r/31:Nat)

private def locators :=
  0x5b47352e29261805544e41362d1b11044937221a110e0800615439362c251d063c36322d221812056359522b26120e08423834241f190a00453c3936321b0b044e4a473b3128211c706d68615e4b2d286545251a15120e0038332a211b17141149413b21110e0a0563514b3820170c025d4f433b352c22146360523f3021180b443e322e2a231b0e433c39261b150800665f574f4b2d25005c524c3f28201a125f4b4733251508044336312d291f18023f393227231a0a07494640332c1d0b054a38261914100d0129221815100c0600413a36332c0c05014b483e39322b1e0e5a51463c321f09016f665c4e2a1812066a5b52453f3b2b13

def spot (r t : Nat) := (locators >>> (64*r+8*t)) &&& 255
def index (r t : Nat) := ((4051-(↑(4064*r/31:Nat):Int)+spot r t)%4064).toNat
def place (a : Int) (r t : Nat) := lower a (r+1)+spot ((r+1)%31) t

set_option maxHeartbeats 1200000 in
private theorem table (r : Fin 31) (t : Fin 8) :
    let d := spot r.val t.val
    let i := index r.val t.val
    let w := evolve (Direction.Cascade.key >>> i) (t.val+1)
    d+3≤115 ∧ (t.val<7 → d+3≤spot r.val (t.val+1)) ∧ i≤4045 ∧
      w.testBit 0=false ∧ w.testBit 1=true ∧ w.testBit 2=false := by
  decide +revert +kernel

theorem start (a : Int) (r : Nat) : lower a (r+1)≤place a r 0 := by unfold place;omega

theorem last (a : Int) (r : Nat) : place a r 7+3≤lower (a-16) r := by
  have e := (table ⟨(r+1)%31,by omega⟩ ⟨7,by decide⟩).1
  dsimp only at e
  unfold place lower
  omega

theorem gap (a : Int) (r t : Nat) (lt : t<7) : place a r t+3≤place a r (t+1) := by
  have e := (table ⟨(r+1)%31,by omega⟩ ⟨t,by omega⟩).2.1 lt
  dsimp only at e
  unfold place
  omega

theorem peak (a : Int) (r t : Nat) (lt : t<8) :
    Peak (frame (Direction.Cascade.profile a) (t+1)) (place a r t) := by
  let n := (r+1)%31
  let i := index n t
  obtain ⟨lo,_,hi,u,v,w⟩ := table ⟨n,by unfold n;omega⟩ ⟨t,lt⟩
  dsimp only at lo hi u v w
  have fit : Fits (Direction.Cascade.profile a) (place a r t) 19 (Direction.Cascade.key >>> i) := by
    intro k hk
    have before : place a r t+k-a< -224 := by
      unfold place lower
      unfold n at lo
      omega
    have loc : ((place a r t+k-a+4304)%4064).toNat=i+k := by
      have div : 4064*(r+1)/31=4064*n/31+4064*((r+1)/31) := by
        rw [show 4064*(r+1)=4064*n+31*(4064*((r+1)/31)) by unfold n;omega,
          Nat.add_mul_div_left _ _ (by decide)]
      unfold place lower i index
      unfold index at hi
      rw [div]
      unfold n at *
      omega
    rw [Direction.Cascade.profile,Direction.Cascade.ether.periodic _ before,loc,
      Nat.testBit_shiftRight,Nat.add_comm]
  refine ⟨?_,?_,?_⟩
  · have b := read fit (t+1) 0 (by omega)
    rw [Int.natCast_zero,Int.add_zero] at b
    exact b.trans u
  · exact (read fit (t+1) 1 (by omega)).trans v
  exact (read fit (t+1) 2 (by omega)).trans w

private theorem reverse {x y : Row} {a : Int} (h : Peak (frame y 1) a)
    (eq : ∀ i<a+3, frame x 1 i=frame y 1 i) : ∀ i<a, x i=y i := by
  have p : Peak (frame x 1) a := by
    rw [Peak,eq a (by omega),eq (a+1) (by omega),eq (a+2) (by omega)]
    exact h
  have a1 : x (a-1)=y (a-1) := by
    have z := eq (a-1) (by omega)
    rw [tick,tick,Int.sub_add_cancel,p.pin,h.pin,Bool.true_or,Bool.true_or] at z
    exact (show ∀ u v : Bool, (u ^^ true)=(v ^^ true) → u=v by decide) _ _ z
  intro i hi
  by_cases atEnd : i=a-1
  · rwa [atEnd]
  apply Direction.Cascade.Alarm.unique (c:=a-1) (t:=1) _ (fun _ _ => eq _ (by omega)) i (by omega)
  intro j lo hi
  rcases (show j=a-1 ∨ j=a by omega) with e|e
  · rwa [e]
  rw [e,p.pin,h.pin]

theorem pull {x : Row} {a : Int} {r : Nat}
    (h : ∀ i<lower (a-16) r, frame x 8 i=Direction.Cascade.profile (a-16) i) :
    ∀ i<lower a (r+1), x i=Direction.Cascade.profile a i := by
  let y := Direction.Cascade.profile a
  have down (d t : Nat) (sum : d+t=7) :
      ∀ i<place a r t, frame x t i=frame y t i := by
    induction d generalizing t with
    | zero =>
      rw [show t=7 by omega]
      have p := peak a r 7 (by decide)
      rw [Ruler.add] at p
      apply reverse p
      intro i hi
      have := last a r
      rw [←Ruler.add,←Ruler.add,Direction.Cascade.profile.advance _ _ (by unfold lower at *;omega)]
      exact h _ (by omega)
    | succ d ih =>
      have p := peak a r t (by omega)
      rw [Ruler.add] at p
      apply reverse p
      intro i hi
      rw [←Ruler.add,←Ruler.add]
      exact ih (t+1) (by omega) i (by have := gap a r t (by omega);omega)
  intro i hi
  have z := down 7 0 rfl i (Int.lt_of_lt_of_le hi (start a r))
  rwa [Ruler.origin,Ruler.origin] at z

theorem restore {x : Row} {a : Int} (r : Nat)
    (h : ∀ i<a, frame x (8*r) i=Direction.Cascade.profile a i) :
    ∀ i<lower (a+16*r) r, x i=Direction.Cascade.profile (a+16*r) i := by
  induction r generalizing x with
  | zero =>
    simp only [Nat.mul_zero,Ruler.origin,Int.natCast_zero,Int.mul_zero,Int.add_zero] at h ⊢
    intro i hi
    exact h i (by unfold lower at hi;omega)
  | succ r ih =>
    rw [show 8*(r+1)=8+8*r by omega,Ruler.add] at h
    apply pull
    rw [show a+16*↑(r+1:Nat)-16=a+16*r by omega]
    exact ih h

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Seam
