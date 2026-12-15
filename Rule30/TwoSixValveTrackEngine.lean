import Rule30.TwoSixValveTrackFlow

/-!
A complete controller with discovered sensor positions. Neither
the instruction nor the alarm calls Board.tap. All reads come
from the positions obtained by successive physical pulses.
-/
namespace Rule30.Two.Six.Valve.Track
open Ray (Table Label)
open Ray.Field (Board Calibrated)
open Log (address Entry)

structure Machine (m : Nat) where
  port : Port
  pc : Label m
  first : Nat
  digits : Nat

variable {m : Nat}

def Dispatch (s : Board) (p : Table m) (u v : Machine m) :=
  ∃ z, Listen s u.port z ∧
    let q := branch s u.port z p u.pc u.first
    ∃ b r, Pass s u.port (Grid.block p q.1) b ∧
      Flow s (Ray.ROM.length m) q.2 b 0 u.first u.digits r ∧
      v=⟨r,q.1,u.first+u.digits+(m+3),u.digits+1⟩

def Output (s : Board) (u : Machine m) (bit : Bool) :=
  ∃ z, Listen s u.port z ∧
    raw s z u.port.now (address (Ray.ROM.length m) (u.first-(m+2)))=bit

structure Encodes (s : Board) (u : Machine m) (a : Entry m) : Prop where
  valid : Log.valid a
  pc : u.pc=a.1
  digits : u.digits=a.2.length
  record : ∃ w, Ready s (Ray.ROM.length m) (w++a.2) u.port ∧ u.first=w.length

variable {s : Board} {p : Table m} {a : Entry m} {u v f : Machine m}

theorem Dispatch.unique (x : Dispatch s p u v) (y : Dispatch s p u f) : v=f := by
  obtain ⟨z,r,b,c,g,e,rfl⟩ := x
  obtain ⟨z',r',b',c',g',e',rfl⟩ := y
  rw [←r.unique r'] at g' e' ⊢
  rw [←Pass.unique g g'] at e'
  rw [Flow.unique e e']

theorem Output.unique {b d : Bool} (x : Output s u b) (y : Output s u d) : b=d := by
  obtain ⟨z,g,rfl⟩ := x
  obtain ⟨z',g',rfl⟩ := y
  rw [g.unique g']

theorem Encodes.command (h : Encodes s u a) (p : Table m) {z : Line} (l : Listen s u.port z) :
    branch s u.port z p u.pc u.first=select a.1 (data a.2 0) (p a.1) := by
  obtain ⟨w,g,y⟩ := h.record
  have t := h.valid.1
  have d := h.valid.2 0
  have x : u.first<(w++a.2).length := by simp only [List.length_append,y];omega
  have e : (w++a.2)[u.first]=data a.2 0 := by
    rw [List.getElem_append_right (by omega)]
    simp only [y,Nat.sub_self,data,List.getElem?_eq_getElem t,Option.getD_some]
  rw [g.choice l p u.pc x (by rw [e];exact d),e,h.pc]

theorem report {w ds : List Nat} (p : Table m) (q : Label m)
    (h : Ready s (Ray.ROM.length m) (w++Grid.block p q++ds) u.port)
    (j : u.first=w.length+(m+3)) : Output s u (Grid.bit p q) := by
  obtain ⟨z,g⟩ := h.known
  have f : Listen s u.port z := g
  refine ⟨z,f,?_⟩
  rw [j,show w.length+(m+3)-(m+2)=w.length+1 by omega]
  have l : address (Ray.ROM.length m) (w.length+1)<u.port.width+3 := by
    rw [h.index]
    simp only [address,List.length_append,Grid.size]
    omega
  rw [f.raw_eq h.valid.1 l]
  have r := h.tape
  rw [Grid.block,←List.append_assoc,List.append_assoc (w++Log.raw (Grid.guard p q))] at r
  exact Grid.flag r

theorem Encodes.step (h : Encodes s u a) (r : Head s) (p : Table m) :
    ∃ v, Dispatch s p u v ∧ Encodes s v (Finite.step p a) ∧
      Output s v (Grid.bit p (Finite.step p a).1) := by
  obtain ⟨w,g,y⟩ := h.record
  obtain ⟨z,e⟩ := g.known
  have f : Listen s u.port z := e
  let q := select a.1 (data a.2 0) (p a.1)
  obtain ⟨b,x,t⟩ := g.send (Grid.legal p q.1)
  obtain ⟨c,k,l⟩ := t.flow r q.2 h.valid.2 (by decide : 0<6)
  let v : Machine m := ⟨c,q.1,u.first+u.digits+(m+3),u.digits+1⟩
  have j : v.first=(w++a.2).length+(m+3) := by
    simp only [v,y,h.digits,List.length_append]
  refine ⟨v,?_,?_,report p q.1 l j⟩
  · refine ⟨z,f,?_⟩
    rw [h.command p f]
    exact ⟨b,c,x,by rw [y,h.digits];exact k,rfl⟩
  refine ⟨h.valid.step p,rfl,?_,w++a.2++Grid.block p q.1,l,?_⟩
  · simp only [v,Finite.step,Six.length,h.digits]
  simp only [j,List.length_append,Grid.size]

end Rule30.Two.Six.Valve.Track
