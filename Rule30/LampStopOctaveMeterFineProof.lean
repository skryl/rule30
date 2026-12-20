import Rule30.LampStopOctaveMeterFine

/-!
Lift the packed absence test to all actual continuations using the
original reader certificates. Nine ticks of lateness now suffice for
permanent exclusion, independent of the eventual output polarity.
-/
namespace Rule30.LampStop.Octave.Meter.Fine
open HiddenFollow.Phase
open HiddenTile.Fir (view)
open Grid.Revisit.PhaseCounter.Delay
open Scan (Mark readers)
open Ruler (frame)
open Packet (Has evolve)
open Wander (Cmd space time value)
open Tally (mark)

private theorem add (a n k : Nat) : evolve a (n+k)=evolve (evolve a n) k := by
  induction n generalizing a with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih => rw [Nat.succ_add,evolve,evolve,ih]

variable {x : Row} {i t r a n c : Nat} {j : Int} {s : State} {v : List Nat}

private theorem direct (h : Has x 0 n a) (l : t<r) (m : 536+r+t≤n) :
    Has (frame x t) 0 (536+(r-t)) (evolve a t) := by
  intro i z
  rw [frame,show (0:Int)+↑i+↑t=0+↑t+↑i by omega]
  exact h.after t (m:=536+(r-t)) (by omega) _ z

theorem known (h : Has x 0 n a) (u : Scan.chart .last v r n a c=true) (l : t<r) :
    Has (frame x t) 0 (536+(r-t)) (evolve a t) := by
  induction v generalizing x n a c r t with
  | nil =>
    rw [Scan.chart,Bool.and_eq_true,decide_eq_true_eq] at u
    have e : 536+r+r≤n := u.1
    exact direct h l (by omega)
  | cons k v ih =>
    simp only [Scan.chart,Bool.and_eq_true,decide_eq_true_eq] at u
    obtain ⟨⟨⟨⟨_,m⟩,_⟩,q⟩,z⟩ := u
    change 536+r+k≤n at m
    by_cases g : t<k
    · exact direct h l (by omega)
    have a1 := ((TagRelay.Sixteen.Ending.begin h).advance q).1
    have a2 := ih a1 z (t:=t-k) (by omega)
    rwa [←Ruler.add,←add,Nat.add_sub_of_le (by omega),show r-k-(t-k)=r-t by omega] at a2

theorem reader (h : s.On x j) (w : Unary.Read x j s.phase) (l : t<mark s)
    (p : 511≤i) (q : i<519+(mark s-t)) (d : Bool) :
    ¬Mark (frame (view x (j-1194)) t) i d := by
  have f : Has (view x (j-1194)) 0 1194 (body true s.phase) := by
    intro i z
    rw [view,Int.zero_add]
    exact (w i z).symm
  have u : Has (view x (j-1194)) (0+↑(1194:Nat)) s.width s.code := by
    intro i z
    rw [view,show j-1194+(0+↑(1194:Nat)+↑i)=j+↑i by omega]
    exact (h i z).symm
  exact excluded (step (checked s) l) (known (f.append u) (readers s) l) p q d

variable {T P : Nat} {w : List Cmd}

theorem late (h : Receiver x j T w P) (a : Bridge.Arrival x j P s t)
    (l : T+9≤t+mark s+time (Tap.value s) w) (n : Nat) :
    ¬detector.fires (run x n) := by
  have r := h.fit
  have p := h.east
  have b := (Watch.clock a h.cold).2
  rw [r] at b
  apply stopped (h.cap (fun k w1 => b k (by omega))) _ n
  obtain ⟨o,q,m,_,g,z⟩ := Wander.shadow a h.cold
  intro k v bad
  by_cases y : k≤q
  · have f := Tally.installed (fun _ => false) j (P+k) (Wander.code w++[.sample])
    apply Wander.dark (i:=0-↑k) f (by omega) (by rw [(Wander.sizes _).2.2];omega) false
    intro b1 b2
    have u := z (u:=k) (i:=0-↑k+↑b1) f (by omega) (by omega) y (by omega)
    rw [←u,frame,show (0:Int)-↑k+↑b1+↑k=0+↑b1 by omega]
    exact bad b1 b2
  have c := Wander.skip h.cold
  rw [(Wander.sizes w).1,(Wander.sizes w).2.1] at c
  have y1 : Unary.Read (frame x q) (j-↑(space w)) o.phase := (c.1.wait m.1).rephase m.2.2
  apply reader m.2.1 y1 (t:=k-q) (i:=519+T-k) (by omega) (by omega) (by omega) false
  intro i1 b1
  rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega),view,frame,
    show j-↑(space w)-1194+(↑(519+T-k:Nat)+↑i1)+↑k=0+↑i1 by omega]
  exact bad i1 b1

end Rule30.LampStop.Octave.Meter.Fine
