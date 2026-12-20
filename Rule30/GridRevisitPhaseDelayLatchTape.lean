import Rule30.GridRevisitPhaseDelayLatch
import Rule30.HiddenFollowPairBridge

/-!
An unbounded bank of two-pin slots, addressed by the first high
query. The data affect only the response time of their own slot.
All earlier data are kept independent.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
open HiddenFollow HiddenFollow.Phase
open Pair (Bits)
open Pair.Converter (level)
open HiddenTile
open Relay (put)
open Ruler (frame)
open Bridge (Arrival)

def home (j : Int) (k : Nat) := j+764+702*↑k
def data (j : Int) (k : Nat) := home j k+337
def query (j : Int) (k : Nat) := home j k+342
def First (f : Bits) (k : Nat) := f k=true ∧ ∀i,i<k → f i=false
def Board (x : Row) (j : Int) (f w : Bits) :=
  Strip x j 764 (level 2) ∧ ∀k,Strip x (home j k) 702 (word (f k) (w k))

def load (j : Int) (x : Row) (f w : Bits) : Row := fun r =>
  if r<j then x r else if r<j+764 then (level 2).testBit (r-j).toNat else
    let a := (r-(j+764)).toNat
    (word (f (a/702)) (w (a/702))).testBit (a%702)
def arrival (k : Nat) (d : Bool) := 878+612*k+34*d.toNat

variable {x : Row} {j : Int} {f w : Bits} {k t : Nat}

theorem loaded (j : Int) (x : Row) (f w : Bits) : Board (load j x f w) j f w := by
  constructor
  · intro i l
    rw [load,if_neg (by omega),if_pos (by omega),show (j+↑i-j).toNat=i by omega]
  intro k i l
  rw [load,if_neg (by unfold home;omega),if_neg (by unfold home;omega)]
  dsimp only
  rw [show (home j k+↑i-(j+764)).toNat/702=k by unfold home;omega,
      show (home j k+↑i-(j+764)).toNat%702=i by unfold home;omega]

theorem west (j : Int) (x : Row) (f w : Bits) (i : Int) (l : i<j) :
    load j x f w i=x i := if_pos l

theorem east (j : Int) (x : Row) (f w : Bits) (n : Nat)
    (h : ∀i,n≤i → f i=false ∧ w i=false) (r : Int) (l : home j n≤r) :
    load j x f w r=(word false false).testBit ((r-(j+764)).toNat%702) := by
  have e := h ((r-(j+764)).toNat/702) (by unfold home at l;omega)
  simp only [load,if_neg (show ¬r<j by unfold home at l;omega),
    if_neg (show ¬r<j+764 by unfold home at l;omega),e.1,e.2]

theorem raw (h : Board x j f w) (k : Nat) : x (query j k)=f k ∧ x (data j k)=w k := by
  constructor
  · rw [query,show home j k+342=home j k+↑(342:Nat) by omega,h.2 k 342 (by decide),pins]
    simp
  rw [data,show home j k+337=home j k+↑(337:Nat) by omega,h.2 k 337 (by decide),pins]
  simp

theorem select (j : Int) (x : Row) (f w : Bits) (k : Nat) (q d : Bool) :
    put (put (load j x f w) (query j k) q) (data j k) d=
      load j x (Pair.replace f k q) (Pair.replace w k d) := by
  funext r
  by_cases l : r<j+764
  · simp only [put,if_neg (show r≠data j k by unfold data home;omega),
      if_neg (show r≠query j k by unfold query home;omega),load,if_pos l]
  dsimp only [load,put,data,query,home,Pair.replace]
  simp only [if_neg (show ¬r<j by omega),if_neg l]
  symm
  rw [pins]
  symm
  rw [pins (f _) (w _)]
  by_cases e : (r-(j+764)).toNat/702=k
  · rw [if_pos e,if_pos e]
    simp only [show (r=j+764+702*↑k+337)=((r-(j+764)).toNat%702=337) by apply propext;omega,
        show (r=j+764+702*↑k+342)=((r-(j+764)).toNat%702=342) by apply propext;omega]
    split
    · rfl
    split <;> rfl
  rw [if_neg e,if_neg e,if_neg (show r≠j+764+702*↑k+337 by omega),
    if_neg (show r≠j+764+702*↑k+342 by omega)]

theorem through (h : Board x j f w) (a : ∀i,i<k → f i=false) (e : Wave x (home j k) t) :
    Wave x (j+764) (t+612*k) := by
  induction k generalizing t with
  | zero => simpa [home] using e
  | succ k ih =>
    have y := h.2 k
    rw [a _ (by omega)] at y
    rw [show home j (k+1)=home j k+702 by unfold home;omega] at e
    have u := ih (fun i l => a i (by omega)) (relay y e)
    rwa [show t+612*(k+1)=t+612+612*k by omega]

theorem cross (h : Board x j f w) (a : First f k) :
    Wave x (j+764) (delay (w k)+612*k) := by
  have y := h.2 k
  rw [a.1] at y
  exact through h a.2 (launch y)

theorem sleep (h : Board x j f w) (a : ∀i,f i=false) (t : Nat) : Quiet x (j+764) t := by
  have y (t k : Nat) : Strip (frame x t) (home j k) 702
      (Pair.layer 702 (block (w k)) (2+t)) := by
    induction t generalizing k with
    | zero =>
      rw [Ruler.origin,Nat.add_zero,←dormant,←a k]
      exact h.2 k
    | succ t ih =>
      have z := (ih (k+1)).trim (m:=2) (by decide) ((idle _).1.parts (2+t)).2
      rw [show home j (k+1)=home j k+702 by unfold home;omega] at z
      exact step (ih k) z
  intro r _
  have z := (y r 0).trim (m:=2) (by decide) ((idle _).1.parts (2+r)).2
  simpa [home] using z

theorem prepare (h : Board x j f w) (e : Quiet x (j+764) t) :
    Strip (frame x t) j 764 (level (2+t)) := by
  induction t with
  | zero => rw [Ruler.origin];exact h.1
  | succ t ih =>
    have y := ih (fun i l => e i (by omega))
    have g := Pair.Converter.parts (2+t)
    have z := Pace.join (j:=j+764) (l:=764)
      (by rwa [show j+764-↑(764:Nat)=j by omega]) (e t (by omega)) g.1
    rw [show j+764-↑(764:Nat)=j by omega] at z
    exact z.next.trim (by decide) g.2.2

theorem dark (h : Board x j f w) (e : Quiet x (j+764) t) :
    Border (frame x t) j (24+t) := by
  rw [show 24+t=22+(2+t) by omega]
  exact ⟨_,fun i l => prepare h e i (by omega),(Pair.Converter.parts (2+t)).2.1⟩

theorem read (h : Board x j f w) (a : First f k) :
    Arrival x j 24 State.low (arrival k (w k)) := by
  have q := cross h a
  let n := delay (w k)+612*k
  have z := prepare h q.1
  rw [level,show (17+(2+(delay (w k)+612*k)))%34=0 by unfold delay;omega,Pair.layer] at z
  obtain ⟨u,v,_⟩ := Pair.Converter.convert z q.2.1
  have b : n+591=arrival k (w k) := by unfold n delay arrival;omega
  rw [←Ruler.add,b] at v
  refine ⟨?_,v,by change _=18%34;unfold arrival;omega⟩
  intro t l
  by_cases r : t<n
  · exact dark h (fun i g => q.1 i (by unfold n at r;omega))
  have d := u (t-n) (by omega)
  rw [←Ruler.add,Nat.add_sub_of_le (by omega)] at d
  exact d.rephase (by unfold n delay at *;omega)

end Rule30.Grid.Revisit.PhaseCounter.Delay.Latch
