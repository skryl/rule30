import Rule30.TagRelayApexRescue

/-! Six early clock samples, a blank interval and one status bit on
the single site −871. The companion status bit is Rescue.wire. -/
namespace Rule30.TagRelay.Apex.Solo
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)
open Rule30.Packet (Has evolve)
open Rotor.Front.Pair.Compass (stock Lane bit)
open Ruler (frame)
open Fir (view)
open Guardian (Mode)
set_option maxRecDepth 48000
set_option maxHeartbeats 160000000
set_option Elab.async false

def site : Int := -871

def background (t : Nat) := bit (-151+10*↑(t-662:Nat))

variable {x y : Row} {i : Nibble} {n t : Nat} {r : Receiver}

theorem extend (h : Corridor x n i) :
    ∃z,Trigger z i ∧ ∀j,plan.rail n-2≤j → x j=z j := by
  let z : Row := fun j => if j<0 then west j else x j
  refine ⟨z,⟨fun j q => if_pos q,?_⟩,?_⟩
  · intro j q
    rw [←samePulse,←h.2.2 _ q]
    simp [z,show ¬(j:Int)<0 by omega]
  intro j q
  unfold z
  split
  · exact h.2.1 _ q ‹_›
  rfl

theorem seen (g : Ready x (route r n y) i) (l : 148≤n) (t : Nat)
    (u : t≤1620) (b : Bool) (a : ∀z,Trigger z i → run z t (-226)=b) :
    run x (662+t) site=b := by
  obtain ⟨z,h,e⟩ := extend (routed g l)
  have p := Ruler.same e t (-226-↑t) (by change -1736-9*(n:Int)-2≤_;omega)
  rw [frame,frame,Int.sub_add_cancel,a z h,start,Fir.view_run,←run_add,view] at p
  exact p

private def samples : Nat → Nat → Nat → Bool
  | 0,_,_ => true
  | k+1,t,v => decide (v.testBit (437-t)=(t<22 && (0x2f3fa3:Nat).testBit t || t==437)) &&
      samples k (t+1) (evolve v 1)

private theorem sound {k t v s : Nat} (h : samples k t v=true) (l : s<k) :
    (evolve v s).testBit (437-(t+s))=((t+s)<22 && (0x2f3fa3:Nat).testBit (t+s) || t+s==437) := by
  induction k generalizing t v s with
  | zero => omega
  | succ k ih =>
    rw [samples,Bool.and_eq_true,decide_eq_true_eq] at h
    cases s with
    | zero => simpa [evolve] using h.1
    | succ s =>
      rw [show t+s.succ=t+1+s by omega]
      exact ih h.2 (by omega)

private theorem setup : samples 438 0 (Fixed.shared >>> 2659)=true := by decide +kernel

theorem initial (g : Ready x (route r n y) i) (l : 148≤n) (b : t≤437) :
    run x t site=(t<22 && (0x2f3fa3:Nat).testBit t || t==437) := by
  have p : Has x (-1308) 875 (Fixed.shared >>> 2659) := by
    intro k u
    have q := Fixed.ready i
    rw [Nat.testBit_shiftRight,Beacon.identical g q l _ (by omega) (by omega),
      q.base _ (by omega),Fixed.lower,if_neg (by omega)]
    congr 1
    omega
  have e := (p.after t (m:=438-t) (by omega)) (437-t) (by omega)
  rw [show -1308+↑t+↑(437-t:Nat)=site by unfold site;omega] at e
  rw [←e]
  simpa using sound setup (show t<438 by omega)

private theorem simple (i : Nibble) :
    (evolve (packed i) 189).testBit 2649=true ∧
    (evolve (packed i) 603).testBit 2235=true := by decide +revert +kernel

private theorem first (h : Trigger x i) (u : t=189 ∨ t=603) : run x t (-226)=true := by
  have h0 : (evolve (packed i) t).testBit (2838-t)=true := by
    rcases u with rfl|rfl
    · exact (simple i).1
    exact (simple i).2
  rw [h.has.after (m:=2839-t) t (by omega) _ (by omega),
    show (-3064:Int)+↑t+↑(2838-t:Nat)= -226 by omega] at h0
  exact h0

private def strides := List.replicate 339 true ++ [false]

private theorem narrow (i : Nibble) :
    Stride.checkSteps (evolve (packed i) 1018) 1821 3464 (packed i) strides=true ∧
    (evolve (packed i) 1018).testBit 1820=true := by decide +revert +kernel

private theorem middle (h : Trigger x i) : run x 1018 (-226)=true := by
  have p := Stride.sound h.has (narrow i).1
  rw [show Stride.elapsed strides=1018 by decide +kernel] at p
  have q := (narrow i).2
  rw [p _ (by decide),show (-3064:Int)+↑(1018:Nat)+↑(1820:Nat)= -226 by decide] at q
  exact q

theorem through (h : Trigger x i) (k : Nat)
    (_u : k≤1620) (v : tick i≤k)
    (b : -226-↑(tick i)≤gap i-2+↑((k-tick i)/10:Nat)) :
    run x k (-226)=stock (90+k) (-226-↑k) := by
  have a : Lane .right (frame x (tick i)) (90+tick i) (gap i-3) := h.entered.2
  have z := Ash.corridor a (r:=k-tick i) (i:= -226-↑k) (by omega)
  rw [←Ruler.add,show tick i+(k-tick i)=k by omega,
    show 90+tick i+(k-tick i)=90+k by omega,frame,Int.sub_add_cancel] at z
  exact z

theorem air {v : Bool} (h : Trigger x i) (k c : Nat) (b : k≤2838)
    (d : Sixteen.Ending.check (2839-k) (evolve (packed i) k) k 3464 (packed i)
      18446744073709551615 c=true)
    (r : (evolve (packed i) k).testBit (2838-k)=v) : run x k (-226)=v := by
  have a : Has (view x (-3064)) 0 3464 (packed i) := by
    intro j q
    simpa [view] using h.has j q
  rw [((Sixteen.Ending.begin a).advance d).1 _ (by omega),frame,Fir.view_run,view,
    show (-3064:Int)+(0+↑(2838-k:Nat)+↑k)= -226 by omega] at r
  exact r

private theorem final (h : Trigger x i) : run x 1238 (-226)=true := by
  by_cases p : i=5 ∨ i=6 ∨ i=9
  · rcases p with rfl|rfl|rfl
    · exact air h _ path5 (by decide) (by decide +kernel) (by decide +kernel)
    · exact air h _ path6 (by decide) (by decide +kernel) (by decide +kernel)
    exact air h _ path9 (by decide) (by decide +kernel) (by decide +kernel)
  have a : tick i≤1238 ∧ -226-↑(tick i)≤gap i-2+↑((1238-tick i)/10:Nat) := by
    exact (show ∀j : Nibble,¬(j=5 ∨ j=6 ∨ j=9) →
      tick j≤1238 ∧ -226-↑(tick j)≤gap j-2+↑((1238-tick j)/10:Nat)
      by decide +kernel) i p
  rw [through h _ (by decide) a.1 a.2]
  decide +kernel

theorem high (g : Ready x (route r n y) i) (l : 148≤n)
    (b : t=0 ∨ t=437 ∨ t=851 ∨ t=1265 ∨ t=1680 ∨ t=1900) : run x t site=true := by
  rcases b with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [initial g l (by decide)];decide
  · rw [initial g l (by decide)];decide
  · exact seen g l 189 (by decide) true (fun _ h => first h (Or.inl rfl))
  · exact seen g l 603 (by decide) true (fun _ h => first h (Or.inr rfl))
  · exact seen g l 1018 (by decide) true (fun _ h => middle h)
  exact seen g l 1238 (by decide) true (fun _ h => final h)

end Rule30.TagRelay.Apex.Solo
