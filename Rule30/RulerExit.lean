import Rule30.RulerCarry
import Rule30.ZeroTest

/-!
A finite countdown chooses which launch sends the exit trit. The same
trit collides with every exposed register digit on its way along the
wire. Each result is the XOR of the register bit and the continue bit.
-/
namespace Rule30.Ruler.Exit
open Packet Plan.Packed
open Weighted (Q Op pad code chunk chunk_sound Ready)
open Countdown (Loaded)
open CountRail (beats)

def path (b : Bool) (p : Fin 5) : Nat :=
  if b then [0x7e38710,0x2a78710,0x4a78710,0x4a78710,0x4a78710][p.val]!
  else [0x64e9210,0x5459210,0x78f9210,0x5ef9210,0x66f9210][p.val]!

def actual (b : Bool) : Q := if b then 1 else 0
def phase (n : Nat) : Fin 5 := ⟨min n 4,by omega⟩
def next (p : Fin 5) := phase (p.val+1)
def row (b : Bool) (p : Fin 5) := join 1 20 (code pad) (path b p)

private theorem stages : ∀ b p,
    agree 16 (path b p) (trit.state (actual b)) = true ∧
    27 ≤ (chunk 47 (row b p) 4).1 ∧
    agree 27 (chunk 47 (row b p) 4).2 (path b (next p)) = true := by decide +kernel

def wait (p : Fin 5) (r : Fin 20) :=
  if r.val = 4 then (if p.val = 1 then 19 else 15)
  else if r.val = 14 then (if p.val = 1 then 27 else 23)
  else [8,6,8,7,0,9,11,10,14,12,14,12,14,13,0,15,17,16,20,18][r.val]!

def check (b : Bool) (p : Fin 5) (r : Fin 20) :=
  let a := wait p r
  let w := chunk 47 (row b p) (a/3)
  decide (19-r.val+1+2*(a%3) ≤ w.1) &&
    ((evolve w.2 (a%3)).testBit (19-r.val) == b)

set_option maxHeartbeats 2500000 in
private theorem verify : ∀ b p r, check b p r = true := by decide +kernel

variable {x : Row} {b : Bool} {j : Int} {p : Fin 5}

private theorem see (h : Has x j 47 (row b p)) (r : Fin 20) :
    run x (wait p r) (j+↑(wait p r)+↑(19-r.val)) = b := by
  have ok := verify b p r
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at ok
  have saved := chunk_sound h (wait p r / 3) (by omega)
  have out := (saved.after (m:=19-r.val+1) (wait p r % 3) ok.1) (19-r.val) (by omega)
  rw [ok.2,← run_add,Int.add_assoc j,← Int.natCast_add,
      show 3*(wait p r/3)+wait p r%3 = wait p r by omega] at out
  exact out.symm

private theorem track {n : Nat} (left : Weighted.Tape x 0 [])
    (head : Has x 0 27 (path b 0)) :
    Has (run x (12*n)) (↑(12*n)-20*↑n-20) 47 (row b (phase n)) := by
  have trit : Ready x 0 (actual b) [] := ⟨left,head.replace (by decide) (stages _ _).1⟩
  have lead (i : Nat) :
      Has (run x (12*i)) (↑(12*i)-20*↑i-20) 20 (code pad) := by
    simpa using (advance trit i).tape 0
  apply (lead n).append (m:=27) (b:=path b (phase n))
  rw [show ↑(12*n)-(20:Int)*↑n-20+↑(20:Nat) = ↑(12*n)-20*↑n by omega]
  induction n with
  | zero => exact head
  | succ n ih =>
    have block := (lead n).append (m:=27) (b:=path b (phase n)) (by
      rw [show ↑(12*n)-(20:Int)*↑n-20+↑(20:Nat) = ↑(12*n)-20*↑n by omega]
      exact ih)
    have ok := (stages b (phase n)).2
    change Has _ _ 47 (row b (phase n)) at block
    have out := (chunk_sound block 4 (by have := ok.1; omega)).replace ok.1 ok.2
    have ph : next (phase n) = phase (n+1) := by
      apply Fin.ext; simp only [next,phase]; omega
    rw [ph,← run_add,show 12*n+3*4=12*(n+1) by omega,
      show ↑(12*n)-(20:Int)*↑n-20+↑(3*4:Nat) = ↑(12*(n+1))-20*↑(n+1) by omega] at out
    exact out

def interval (d : Nat) := 12*(d/20)+wait (phase (d/20)) (Engine.rem20 d)

private theorem baseline (left : Weighted.Tape x 0 [])
    (head : Has x 0 27 (path b 0)) (d : Nat) :
    frame x (interval d) (site d) = b := by
  let r := Engine.rem20 d
  let p := phase (d/20)
  have z := see (track (n:=d/20) left head) r
  rw [← run_add] at z
  rw [frame,interval]
  rw [← z]
  congr 1
  unfold site r Engine.rem20
  dsimp only
  omega


private def right : Row := fun j => background (j-27)
def clock : Row := fun j => if j < 0 then background j
    else if j < 27 then (Countdown.phase 3).testBit j.toNat else right j

private theorem before (u : Row) (h : ∀ j < 0, u j = background j) :
    Weighted.Tape u 0 [] := by
  intro k i hi
  rw [h _ (by omega),background]
  congr 1
  omega

private theorem oscillate (n : Nat) (j : Int) (hj : 27 ≤ j) :
    frame clock (12*n) j = right j := by
  rw [same (x:=clock) (y:=right) (a:=27) (fun k hk => by
    simp [clock,show ¬k < 0 by omega,show ¬k < 27 by omega]) _ _ hj]
  have tr (t : Nat) (k : Int) : run right t k = run background t (k-27) := by
    induction t generalizing k with
    | zero => rfl
    | succ t ih =>
      rw [run,run,step,step,ih,ih,ih,show k-1-27=k-27-1 by omega,show k+1-27=k-27+1 by omega]
  rw [frame,tr,show j+↑(12*n)-27=j-27+↑(12*n) by omega]
  exact congrFun (steady n) (j-27)

private theorem header (n : Nat) :
    Has (frame clock (12*n)) 0 27 (Countdown.phase (3+n)) := by
  induction n with
  | zero =>
    intro i hi
    rw [origin,clock,if_neg (by omega),if_pos (by omega)]
    simp
  | succ n ih =>
    have safe : Has (frame clock (12*n)) (0+↑(27:Nat)) 40 CountRail.guard := by
      intro i hi
      have table : ∀ i : Fin 40, CountRail.guard.testBit i.val = background i.val :=
        by decide +kernel
      rw [oscillate _ _ (by omega),right,show (0:Int)+↑(27:Nat)+↑i-27=↑i by omega]
      exact table ⟨i,hi⟩
    have y := (ih.append safe).after (m:=27) 12 (by decide)
    intro i hi
    rw [Nat.mul_succ,add,← Nat.add_assoc,Countdown.phase,Countdown.beat,
      Nat.testBit_and,show (ones 27).testBit i = true by simp [hi],Bool.and_true,y _ hi]
    rw [frame]
    congr 1
    omega

def engine : Engine where
  x := clock
  period := 32
  delay := 0
  flag := true
  fast := by decide
  left := before _ (fun j h => if_pos h)
  reset := by
    intro j hj
    by_cases lt : j < 27
    · have z := header 32 j.toNat (by omega)
      rw [show 3+32=32+3 by decide,Countdown.add_period,
        show (0:Int)+↑j.toNat=j by omega] at z
      rw [← z,clock,if_neg (by omega),if_pos lt]
    · exact (oscillate 32 _ (by omega)).trans (by
        simp [clock,show ¬j < 0 by omega,lt])
  launch := by
    refine ⟨before clock (fun j h => if_pos h),?_⟩
    have z := header 0
    rw [origin] at z
    exact z.replace (by decide) Countdown.slow


def prepared (u : List Op) (q : Q) : Row := fun j =>
  if j < 0 then background j
  else frame (Countdown.encoded 0 (fun _ => false) q u) 36 j

theorem finite (u : List Op) (q : Q) :
    (∀ j < 0, prepared u q j = background j) ∧
    (∀ j ≥ (83:Int)+↑(Weighted.cells u), prepared u q j = false) := by
  constructor
  · exact fun _ h => if_pos h
  · intro j hj
    rw [prepared,if_neg (by omega)]
    have z := same (x:=Countdown.encoded 0 (fun _ => false) q u) (y:=fun _ => false)
       (a:=(83:Int)+↑(Weighted.cells u)) (fun i hi => (Countdown.exterior _ _ _ _).2 i (by omega))
      36 j hj
    rw [z]
    have blank (n : Nat) : run (fun _ => false) n = fun _ => false := by
      induction n with
      | zero => rfl
      | succ n ih => rw [run,ih];rfl
    rw [frame,blank]

private theorem loaded (u : List Op) (q : Q) (n : Nat) (i : Int) (hi : 0 ≤ i) :
    frame (prepared u q) (12*n) i =
      frame (Countdown.encoded 0 (fun _ => false) q u) (12*(3+n)) i := by
  rw [show 12*(3+n)=36+12*n by omega,add]
  exact same (fun j (hj : 0 ≤ j) => if_neg (by omega)) _ _ hi

variable {u : List Op} {q : Q} {h : Nat}
theorem synchronized (s : Square.finish u q = 2) (a : beats u q = 32*h)
    (n : Nat) (hn : n < 32*h) (z : Int) (lo : 0 ≤ z) (hi : z < 27) :
    frame (prepared u q) (12*n) z = frame clock (12*n) z := by
  have actualHead := (Countdown.init 0 (fun _ => false) q u).extended s h a
    (3+n) (by omega) z.toNat (by omega)
  have ideal := header n z.toNat (by omega)
  rw [Countdown.edge,show (0:Int)+↑(12*(3+n))+↑z.toNat=z+↑(12*(3+n)) by omega] at actualHead
  rw [show (0:Int)+↑z.toNat=z by omega] at ideal
  rw [loaded u q n z (by omega),← ideal]
  exact actualHead.symm

theorem preserved (s : Square.finish u q = 2) (a : beats u q = 32*h)
    (k : Nat) (hk : k ≤ 32*h) :
    ∀ j < 0, frame (prepared u q) (12*k) j = frame clock (12*k) j := by
  induction k with
  | zero =>
    intro j hj
    rw [origin,origin,prepared,clock,if_pos hj,if_pos hj]
  | succ n ih =>
    have eq (z : Int) (hz : z < 27) :
        frame (prepared u q) (12*n) z = frame clock (12*n) z := by
      by_cases neg : z < 0
      · exact ih (by omega) z neg
      exact synchronized s a n (by omega) z (by omega) hz
    intro j hj
    rw [Nat.mul_succ,add,add]
    exact light_cone (fun i lo hi => eq _ (by omega))


theorem emitted (s : Square.finish u q = 2) (a : beats u q = 32*h)
    (k : Nat) (hk : k ≤ h) :
    Has (frame (prepared u q) (384*k)) 0 27 (path (decide (k<h)) 0) := by
  have init := Countdown.init 0 (fun _ => false) q u
  have ans :
      Has (run (Countdown.encoded 0 (fun _ => false) q u) (12*(3+32*k)))
        (Countdown.edge 0 (3+32*k)) 27 (path (decide (k<h)) 0) := by
    by_cases lt : k < h
    · have ok := init.trace (32*k+3) (by omega)
      rw [Countdown.cycle,Nat.add_comm (32*k)] at ok
      rw [decide_eq_true lt]
      exact ok
    · have clk := init.collision s h a
      have chk : 27 ≤ (chunk 83 Countdown.fastData 12).1 ∧
          agree 27 (chunk 83 Countdown.fastData 12).2 (path false 0) = true := by decide +kernel
      have out := (chunk_sound clk 12 (by omega)).replace chk.1 chk.2
      rw [← run_add,show 12*(32*h)+3*12=12*(3+32*k) by omega,
        show Countdown.edge 0 (32*h)+↑(3*12:Nat)=Countdown.edge 0 (3+32*k) by
          unfold Countdown.edge;omega] at out
      rw [decide_eq_false lt]
      exact out
  intro i hi
  rw [ans i hi,show 384*k=12*(32*k) by omega,loaded _ _ _ _ (by omega),frame,Countdown.edge]
  congr 1
  omega


theorem mix (x : Row) (d : Nat) (b c : Bool) (head : Has x 0 27 (path b 0))
    (left : ∀ j, site d < j → j < 0 → x j = background j)
    (data : x (site d) = (background (site d) ^^ c)) :
    frame x (interval d) (site d) = (b ^^ c) := by
  let y : Row := fun j => if j < 0 then background j else x j
  have z : frame y (interval d) (site d) = b := by
    apply baseline (before _ (fun _ h => if_pos h))
    intro i hi
    rw [head i hi]
    simp [y,show ¬(i:Int) < 0 by omega]
  have eq (j : Int) (hj : site d < j) : x j = y j := by
    unfold y
    split
    · exact left _ hj (by omega)
    · rfl
  cases c with
  | false =>
    have sameAt (j : Int) (hj : site d ≤ j) : x j = y j := by
      by_cases lt : site d < j
      · exact eq _ lt
      rw [show j=site d by omega,data,Bool.xor_false]
      exact (if_pos (by unfold site; omega)).symm
    rw [same sameAt (interval d) _ (Int.le_refl _),z,Bool.xor_false]
  | true =>
    have edge : Rightmost x y (site d) := by
      refine ⟨?_,eq⟩
      rw [data]
      simp [y,show site d < 0 by unfold site; omega]
    have ne := (front edge (interval d)).1
    rw [z] at ne
    exact (show ∀ a b : Bool, a ≠ b → a=(b ^^ true) by decide) _ _ ne

theorem act (s : Square.finish u q = 2) (a : beats u q = 32*h)
    (i m : Nat) (hk : 2^i*m ≤ h) :
    let d := engine.tap i
    let t := 384*(2^i*m)+interval d
    run (prepared u q) t (site d+↑t) = (decide (2^i*m<h) ^^ decide (m%2=1)) := by
  have seq := preserved s a (32*(2^i*m)) (by omega)
  have dur : 384*(2^i*m) = engine.spacing i*m+0 := by
    change 384*(2^i*m) = 12*(32*2^i)*m+0
    rw [← Nat.mul_assoc,← Nat.mul_assoc];rfl
  rw [show 12*(32*(2^i*m))=384*(2^i*m) by omega] at seq
  change frame _ (384*(2^i*m)+interval (engine.tap i)) _ = _
  rw [add]
  apply mix _ _ _ _ (emitted s a _ hk)
  · intro j hj hj'
    rw [seq j hj',dur]
    have old := engine.intact i m 0 j hj
    rw [origin] at old
    exact old.trans (if_pos hj')
  · rw [seq _ (by unfold site; omega),dur]
    have old := engine.parity i m 0
    rw [origin] at old
    exact old.trans (by rw [show engine.x (site (engine.tap i))=background (site (engine.tap i)) from
      if_pos (by unfold site; omega)])

end Rule30.Ruler.Exit
