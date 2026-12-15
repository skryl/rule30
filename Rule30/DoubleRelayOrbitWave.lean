import Rule30.DoubleRelayOrbitSwitch
import Rule30.PulseCycle
import Rule30.RayPeriod

/-!
Turn an X test into a bit on the left edge of a finite row. The bit
continues at the leading edge forever, with a known alternating sign.
The X control is reversible at any digit, down to the complete orbit.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit
open Routing Routing.Op Packet Ruler

def packLead (q : Bool) : Nat := 19+8*q.toNat
def marker (q : Bool) : Nat := 9+4*q.toNat

structure Lead (x : Row) (q : Bool) : Prop where
  west : ∀ j<0, x j=false
  packet : Has x 0 5 (packLead q)

def left : Row := fun i => decide (i= -1)
def link : Op := ⟨3,5,23,3⟩
def head (x : Row) : Row := fun j => run x 3 (j-3)
def shifted (x : Row) (t : Nat) : Row := fun j => run x t (j-t)
def alt (q : Bool) (t : Nat) := q ^^ decide (t%2=1)

private theorem checked : link.Safe := by constructor <;> decide +kernel

private theorem check (q : Bool) :
    agree 4 (evolve (Plan.Packed.join 1 5 23 (code q)) 3) (marker q)=true ∧
    agree 4 (evolve (Plan.Packed.join 1 5 23 (code q ^^^ (1 <<< 3))) 3)
      (marker (!q))=true := by
  cases q <;> decide +kernel

variable {x : Row} {q : Bool} {a k i : Nat} {e : Cut}

private theorem expose {w : Nat} (h : LeftEq x (link.load left))
    (s : Has x 0 10 w) (v : agree 4 (evolve (Plan.Packed.join 1 5 23 w) 3) (marker q)=true) :
    Lead (head x) q := by
  obtain ⟨l,r⟩ := readied checked h
  have p : Has x (-5) 5 23 := l
  have g := (p.append s).after (m:=4) 3 (by decide)
  have f (j : Int) (hj : j≤0) : head x j=decide (j=0) := by
    have u := r (j-1) (by omega)
    change run x 3 (j-1+3-5)=decide (j-1= -1) at u
    rw [head,show j-3=j-1+3-5 by omega,u]
    simp [show j-1= -1 ↔ j=0 by omega]
  refine ⟨fun j hj => (f j (by omega)).trans (by simp [show j≠0 by omega]),?_⟩
  have one : Has (head x) 0 1 1 := by
    intro j hj
    rw [show j=0 by omega]
    exact (f 0 (by decide)).symm
  have z : Has (head x) 1 4 (marker q) := by
    intro j hj
    rw [head,show (1:Int)+j-3= -5+↑(3:Nat)+j by omega]
    exact g.replace (m:=4) (by decide) v _ hj
  rw [show packLead q=Plan.Packed.join 1 1 1 (marker q) by cases q <;> rfl]
  exact one.append z

theorem bridge (h : LeftEq x (link.load left)) (s : Signal x q) :
    Lead (head x) q ∧ Lead (head (reverse x)) (!q) := by
  have g : LeftEq (reverse x) (link.load left) := by
    intro j hj
    rw [reverse,Recurrent.toggle,if_neg (by omega),h j hj]
  exact ⟨expose h s (check q).1,expose g (Recurrent.changed s 3) (check q).2⟩

theorem Lead.step (h : Lead x q) : Lead (shifted x 1) (!q) := by
  have lower : Has x (-2) 2 0 := by
    intro j hj
    rw [h.west _ (by omega),Nat.zero_testBit]
  have t := (lower.append h.packet).after (m:=5) 1 (by decide)
  constructor
  · intro j hj
    change localRule (x (j-1-1)) (x (j-1)) (x (j-1+1))=false
    rw [h.west _ (by omega),h.west _ (by omega),h.west _ (by omega)]
    rfl
  intro j hj
  rw [shifted,show (0:Int)+j-↑(1:Nat)= -2+↑(1:Nat)+j by omega]
  exact t.replace (m:=5) (by decide) (b:=packLead (!q)) (by cases q <;> decide) _ hj

theorem Lead.many (h : Lead x q) (t : Nat) : Lead (shifted x t) (alt q t) := by
  induction t with
  | zero =>
    rw [show shifted x 0=x by funext j;simp [shifted,run]]
    simpa [alt] using h
  | succ t ih =>
    have v : shifted x (t+1)=shifted (shifted x t) 1 := by
      funext j
      unfold shifted
      rw [Recurrent.translate,←run_add]
      congr 1;omega
    have p : alt q (t+1)=(!alt q t) := by
      by_cases e : t%2=1
      · simp [alt,e,show ¬(t+1)%2=1 by omega]
      simp [alt,e,show (t+1)%2=1 by omega]
    rw [v,p];exact ih.step

def seed (a k : Nat) : Row := fun j =>
  if j<0 then tape a k (link.load left) j
  else if j<10 then (code true).testBit j.toNat else false

def launch (a k : Nat) := head (terminal (run (seed a k)) k)
def lag (k : Nat) := 11*k+3
def length (k : Nat) := 18*k+16
def base (k : Nat) : Int := 18*k+6

theorem loaded (a k : Nat) : Armed (seed a k) a k (link.load left) true := by
  refine ⟨fun j hj => if_pos hj,?_⟩
  intro j hj
  rw [seed,if_neg (by omega),if_pos (by omega),Int.zero_add,show (j:Int).toNat=j by omega]

theorem leading (fa : a<2^k) : Lead (launch a k) (decide (a=0)) := by
  have v := ((loaded a k).run fa).2.2.2
  have g := (bridge v.base v.packet).1
  simpa [flag,launch] using g

theorem alignment (a k : Nat) (j : Int) :
    launch a k j=frame (seed a k) (lag k) (j-base k) := by
  unfold launch head terminal lag base frame
  rw [Recurrent.translate,←run_add]
  congr 1;omega

theorem bounded (a k : Nat) (j : Int) (hj : j≥length k) : launch a k j=false := by
  have u (j : Int) (h : 9<j) : seed a k j=false := by
    rw [seed,if_neg (by omega),if_neg (by omega)]
  rw [alignment,frame]
  have t := Cascade.ahead (seed a k) 9 u (lag k) (9-(j-base k))
    (by unfold length at hj;unfold base;omega)
  rw [Cascade.frame,show (9:Int)+↑(lag k)-(9-(j-base k))=j-base k+↑(lag k) by omega] at t
  exact t

theorem periodic (fa : a<2^k) :
    Rotor.Front.Pulse.eventuallyRepeats (seed a k) := by
  apply Rotor.Front.Pulse.half_period (lag k) (lag k) 1 (-base k-1) (by decide)
  intro j hj
  have f (i : Int) (hi : i< -base k) : frame (seed a k) (lag k) i=false := by
    have g := (leading fa).west (i+base k) (by omega)
    rwa [alignment,Int.add_sub_cancel] at g
  rw [f _ (by omega),f _ (by omega)]

theorem genuine (a : Nat) (j : i<k) (ok : e=.restored → 2^i ∣ a) (t : Nat) :
    run (changed (seed a k) i e) t=run (seed (a ^^^ 2^i) k) (tick i e+t) := by
  have h : East (seed a k) (seed (a ^^^ 2^i) k) := by
    intro s hs
    simp only [seed,if_neg (show ¬s<0 by omega)]
  rw [switch (loaded a k) (loaded (a ^^^ 2^i) k) h j (fun r => ⟨rfl,ok r⟩),run_add]

end Rule30.Two.SignedRelay.Restore.Orbit
