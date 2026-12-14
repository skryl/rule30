import Rule30.PulseLaunch

/-!
Two independent raw inputs start a NAND. The result supplies one
operand of a NOR, which supplies the next NOR and so on. The old
X input keeps controlling another pair of writes on the same row.
-/
namespace Rule30.Rotor.Front.Pulse.Launch
open Ruler

def computer (b : Nor.Payload) (x y : Bool) := seed (Nor.program b) true x y

def answer (n : Nat) : Int := -513-518*n

theorem translate (w : Row) (t : Nat) (j : Int) :
    run (frame w 1943) t j=run w (1943+t) (j+1943) := by
  have a : frame (frame w 1943) t (j-t)=frame w (1943+t) (j-t) := (congrFun (add _ _ _) _).symm
  rw [frame,frame,Int.sub_add_cancel,show j-t+↑(1943+t:Nat)=j+1943 by omega] at a
  exact a

theorem orbit (b : Nor.Payload) (x y : Bool) (n : Nat) :
    let w := computer b x y
    let v := Nor.result b (!(x && y)) n
    run w (1943+1950*n) (answer n)=v ∧
    run w (1943+1950*n) (answer n-2)=b n ∧
    run w (2723+1950*n) (answer n-211)=(v || b n) := by
  have a := Nor.literal (activate (Nor.program b) true x y) n
  rw [translate,translate,translate,
      show Nor.atSite n+1943=answer n by unfold Nor.atSite answer;omega,
      show Nor.atSite n-2+1943=answer n-2 by unfold Nor.atSite answer;omega,
      show Nor.atSite n-211+1943=answer n-211 by unfold Nor.atSite answer;omega,
      show 1943+(1950*n+780)=2723+1950*n by omega] at a
  exact a

theorem feedback (b : Nor.Payload) (x y : Bool) (n : Nat) :
    let w := computer b x y
    run w (1943+1950*(n+1)) (answer (n+1))=
      !(run w (1943+1950*n) (answer n) || run w (1943+1950*n) (answer n-2)) := by
  dsimp only
  rw [(orbit _ _ _ _).1,(orbit _ _ _ _).1,(orbit _ _ _ _).2.1,Nor.result]

theorem both (b : Nor.Payload) (x y : Bool) (n k : Nat) :
    let w := computer b x y
    w (-17)=x ∧ w (-20)=y ∧
    run w (1943+1950*n) (answer n)=Nor.result b (!(x && y)) n ∧
    (run w (272+256*k) (253+256*(k:Int)) ^^
      run w (298+256*k) (279+256*(k:Int)))=(x ^^ decide (k%2=1)) := by
  obtain ⟨a,d⟩ := inputs (Nor.program b) x y
  refine ⟨a,d,(orbit b x y n).1,?_⟩
  have e (t : Nat) (j : Int) (lo : -2457≤j-t) :
      run (computer b x y) t j=run (Gate.seed true x y) t j :=
    light_cone (fun i _ _ => if_neg (by omega))
  rw [e _ _ (by omega),e _ _ (by omega)]
  exact (Gate.together x y k 0).2.2.2

theorem tails (b : Nor.Payload) (x y : Bool) (m l : Nat) (pos : 0<l)
    (rep : ∀ n, m≤n → b (n+l)=b n) :
    eventuallyRepeats (computer b x y) ∧ ∀ j, 0≤j → computer b x y j=false := by
  have cycle := (activate (Nor.program b) true x y).periodic (2*m) (2*l)
    (by omega) (fun n lo => by
      rw [Nor.program,Nor.program,show (n+2*l)%2=n%2 by omega,
          show (n+2*l)/2=n/2+l by omega,rep _ (by omega)])
  obtain ⟨a,d,h,e⟩ := cycle
  constructor
  · apply half_period 1943 1943 d (a-d) h
    intro j lo
    have r := e (j+d) (by omega)
    rw [Int.add_sub_cancel] at r
    exact r
  intro j hj
  rw [computer,seed,if_neg (by omega)]
  exact (Gate.tails _ _ _ _).2 hj

def finite (b : Nor.Payload) (x y : Bool) (n : Nat) : Row := fun j =>
  if j< -2457-2468*n then false else computer b x y j

theorem patch (b : Nor.Payload) (x y : Bool) (n : Nat) (j : Int)
    (outside : j< -2457-2468*n ∨ 0≤j) : finite b x y n j=false := by
  unfold finite
  split
  · rfl
  rw [computer,seed,if_neg (by omega)]
  exact (Gate.tails _ _ _ _).2 (by omega)

theorem replay (b : Nor.Payload) (x y : Bool) {n k : Nat} (le : k≤n) :
    run (finite b x y n) (1943+1950*k) (answer k)=Nor.result b (!(x && y)) k := by
  rw [← (orbit b x y k).1]
  apply light_cone
  intro j lo hi
  exact if_neg (by unfold answer at lo;omega)

/-- With Y set and the payloads clear, changing the single initial
cell X makes every state arrive at a previously agreeing ray. -/
theorem first (n : Nat) :
    let a := computer Nor.zeros false true
    let b := computer Nor.zeros true true
    (∀ t<1943+1950*n, ∀ j : Int, j≤answer n-↑(1943+1950*n:Nat)+t →
       run a t j=run b t j) ∧
    run a (1943+1950*n) (answer n)≠run b (1943+1950*n) (answer n) := by
  dsimp only
  constructor
  · intro t lt j hi
    unfold answer at hi
    by_cases h : t<1943
    · have e := early (Nor.program Nor.zeros) true false true true true h (j-t) (by omega)
      rw [frame,frame,Int.sub_add_cancel] at e
      exact e
    have e := before (activate (Nor.program Nor.zeros) true false true)
      (activate _ true true true) (2*n) (t:=t-1943) (by rw [Nor.duration];omega)
      (j-t) (by rw [Nor.distance];omega)
    rw [← add,← add,show 1943+(t-1943)=t by omega,frame,frame,Int.sub_add_cancel] at e
    exact e
  rw [(orbit _ _ _ _).1,(orbit _ _ _ _).1]
  exact Nor.opposite n

private theorem right_same (x y : Bool) {p q : Program} {i : Nat} (e : SameBefore p q i) :
    ∀ j, -2457≤j →
      stage p (frame (seed p true x y) 1943) i j=stage q (frame (seed q true x y) 1943) i j := by
  induction i with
  | zero =>
    intro j lo
    rw [stage_zero,stage_zero,right _ _ _ _ _ _ lo,right _ _ _ _ _ _ lo]
  | succ i ih =>
    have u := (activate p true x y).orbit i
    have v := (activate q true x y).orbit i
    have eq := e i (by omega)
    intro j lo
    rw [stage_next,stage_next,shift,shift,eq]
    apply light_cone
    intro k low high
    by_cases l : k< -2457
    · rw [u.2 _ l,v.2 _ l,material.eq_1 p i,material.eq_1 q i,eq,dif_pos
          (by unfold address width at *;omega),dif_pos (by unfold address width at *;omega)]
    exact ih (fun k g => e _ (by omega)) _ (by omega)

/-- Compare two entire unedited orbits. A change to the nth payload
is isolated at one site when that operand meets the running value. -/
theorem physical {b c : Nor.Payload} (x y : Bool) (n : Nat)
    (same : ∀ m, m≠n → b m=c m) (j : Int) :
    run (computer c x y) (1943+1950*n) j=
      if j=answer n-2 then c n else run (computer b x y) (1943+1950*n) j := by
  have eq (i : Nat) (v : i≠2*n) : Nor.program b i=Nor.program c i := by
    rw [Nor.program,Nor.program]
    split
    · rw [same _ (by omega)]
    rfl
  have u := (activate (Nor.program b) true x y).orbit (2*n)
  have v := (activate (Nor.program c) true x y).orbit (2*n)
  have z := u.replace (Nor.even b n) (Nor.even c n) (fun i hi => eq i (by omega))
  let k := j+↑(2468*n:Nat)-↑(1943+1950*n:Nat)
  have e : stage (Nor.program c) (frame (computer c x y) 1943) (2*n) k=
      replace (stage (Nor.program b) (frame (computer b x y) 1943) (2*n)) (c n) k := by
    by_cases l : k< -2457
    · exact (v.2 _ l).trans (z.2 _ l).symm
    rw [replace,if_neg (by omega)]
    exact (right_same x y (fun i lo => eq i (by omega)) _ (by omega)).symm
  unfold replace stage shift at e
  rw [Nor.duration,Nor.duration,Nor.distance,Nor.distance,← add,← add,frame,frame,
    show k+ -↑(2468*n:Nat)+↑(1943+1950*n:Nat)=j by unfold k;omega] at e
  simpa only [show k= -2458 ↔ j=answer n-2 by unfold k answer;omega] using e

end Rule30.Rotor.Front.Pulse.Launch
