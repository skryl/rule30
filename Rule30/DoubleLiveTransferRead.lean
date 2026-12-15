import Rule30.DoubleLiveTransferControl
import Rule30.DoubleRecall

/-!
Recover both registers from a current row. The moving right edge
records X+2Y during the outward transfer and 3X+2Y during the return,
up to the fixed instruction offsets below. In both loops a single
missing bead identifies the other coordinate. The edge also bounds
the finite search, so no original input or elapsed time is required.
-/
namespace Rule30.Two.Transfer
open Double.Live
open Double (Edge)

def mark (s : Config PC) : Nat :=
  match s.pc with
  | .drain => 1+64*(s.x+2*s.y)
  | .addY => 2+64*(s.x+1+2*s.y)
  | .back _ => 131+64*(3*s.x+2*s.y)
  | .addX _ => 132+64*(3*s.x+2*(s.y+1))
  | .grow | .stop => 188+192*s.x

private theorem edge_step {x : Row} {r : Int} (h : Edge x r) :
    Edge (Rule30.step x) (r+1) := by
  constructor
  · rw [Rule30.step,localRule,Int.add_sub_cancel,h.1,h.2 _ (by omega),h.2 _ (by omega)]
    rfl
  intro i l
  rw [Rule30.step,localRule,h.2 _ (by omega),h.2 _ (by omega),h.2 _ (by omega)]
  rfl

theorem edge_after {x : Row} {r : Int} (h : Edge x r) (t : Nat) :
    Edge (run x t) (r+↑t) := by
  induction t with
  | zero => simpa [run] using h
  | succ t ih => simpa only [run,Int.natCast_succ,← Int.add_assoc] using edge_step ih

private theorem edge_start (i j : Nat) : Edge (install i j) (1+↑(64*(i+2*j):Nat)) := by
  rw [prepare]
  constructor
  · rw [seed_right,Nat.testBit_two_pow,decide_eq_true rfl]
  intro z l
  obtain ⟨k,rfl⟩ : ∃ k : Nat, z=1+↑k := ⟨(z-1).toNat,by omega⟩
  rw [seed_right,Nat.testBit_two_pow,decide_eq_false (by omega)]

private theorem position (i j n t r : Nat) (a : 1+64*(i+2*j)+64*n+t=r) :
    Edge (run (launch i j n) t) ↑r := by
  rw [launch,← run_add,show (↑r:Int)=1+↑(64*(i+2*j):Nat)+↑(64*n+t:Nat) by omega]
  exact edge_after (edge_start i j) _

variable {s : Config PC} {x : Row}

theorem at_edge (h : Rel s x) : Edge x ↑(mark s) := by
  cases h with
  | drain i j n a =>
    exact position i j n 0 _ (by simp only [mark];omega)
  | addY i j n a =>
    exact position i j n 1 _ (by simp only [mark];omega)
  | back i j k a =>
    exact position i j (i+2+k) 2 _ (by simp only [mark];omega)
  | addX i j k a =>
    exact position i j (i+2+k) 3 _ (by simp only [mark];omega)
  | grow i j v a =>
    exact position i j (last i j) (59+192*v) _ (by simp only [mark,last];omega)
  | stop i j a =>
    exact position i j (last i j) 59 _ (by simp only [mark,last];omega)

/-- Bounded search for the first missing bead. -/
def find (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => if f 0 then 0 else find (fun i => f (i+1)) n+1

private theorem found {f : Nat → Bool} {k fuel : Nat} (l : k≤fuel)
    (h : ∀ n≤k, f n=decide (n=k)) : find f fuel=k := by
  induction fuel generalizing f k with
  | zero => rw [find];omega
  | succ fuel ih =>
    cases k with
    | zero => rw [find,h 0 (by omega)];rfl
    | succ k =>
      rw [find,h 0 (by omega),decide_eq_false (by omega),if_neg (by decide : ¬false=true)]
      congr 1
      apply ih (by omega)
      intro n a
      simp only [h (n+1) (by omega),Nat.succ.injEq]

def count (x : Row) (d fuel : Nat) := find (fun n => run x (64*n+d) 0) fuel

private theorem count_out (i j n t d k f : Nat) (l : k≤f)
    (a : 64*n+t+64*k+d=64*(i+1)+57) : count (run (launch i j n) t) d f=k := by
  apply found l
  intro u w
  have b : (64*n+t+64*u+d)%64=57 := by omega
  let r := (64*n+t+64*u+d)/64
  have eq : 64*n+(t+(64*u+d))=64*r+57 := by unfold r;omega
  have c : r≤i+1 := by unfold r;omega
  rw [← run_add,launch,← run_add,eq,(initial i j).emit,level_b,first_drain i j r c]
  by_cases g : u=k
  · rw [decide_eq_true g,decide_eq_false (by omega)];rfl
  rw [decide_eq_false g,decide_eq_true (by omega)];rfl

private theorem count_back (i j n t d k f : Nat) (l : k≤f)
    (a : 64*n+t+64*k+d=64*(last i j+1)+59) :
    count (run (launch i j n) t) d f=k := by
  apply found l
  intro u w
  have b : (64*n+t+64*u+d)%64=59 := by omega
  let r := (64*n+t+64*u+d)/64
  have eq : 64*n+(t+(64*u+d))=64*r+59 := by unfold r;omega
  rw [← run_add,launch,← run_add,eq,(initial i j).emit,level_c,second_at]
  by_cases g : u=k
  · rw [decide_eq_true g,decide_eq_false (by omega)];rfl
  rw [decide_eq_false g,decide_eq_true (by omega)];rfl

def registers (x : Row) (r : Nat) (q : PC) : Config PC :=
  let units := r/64
  let test := count x 121 units
  let add := count x 184 units
  match q with
  | .drain => ⟨q,test,(units-test)/2⟩
  | .addY => ⟨q,add,(units-add-1)/2⟩
  | .back _ => ⟨q,(units-2-2*test)/3,test⟩
  | .addX _ => ⟨q,(units-4-2*add)/3,add⟩
  | .grow | .stop => ⟨q,(units-2)/3,0⟩

def read (x : Row) (r : Nat) := registers x r (control x)

theorem readback {r : Nat} (h : Rel s x) (e : Edge x ↑r) : read x r=s := by
  have he : r=mark s := by have := e.unique (at_edge h);omega
  rw [read,he,label h]
  cases h with
  | drain i j n a =>
    simp only [registers,mark]
    have z := count_out i j n 0 121 (i-n) ((1+64*((i-n)+2*(j+n)))/64)
      (by omega) (by omega)
    rw [show count (launch i j n) 121 _=i-n from z]
    congr 1;omega
  | addY i j n a =>
    simp only [registers,mark]
    rw [count_out i j n 1 184 (i-n-1) _ (by omega) (by omega)]
    congr 1;omega
  | back i j k a =>
    simp only [registers,mark]
    rw [count_back i j (i+2+k) 2 121 (i+j-k) _ (by omega) (by unfold last;omega)]
    congr 1;omega
  | addX i j k a =>
    simp only [registers,mark]
    rw [count_back i j (i+2+k) 3 184 (i+j-k-1) _ (by omega) (by unfold last;omega)]
    congr 1;omega
  | grow i j v a => simp only [registers,mark];congr 1;omega
  | stop i j a => simp only [registers,mark];congr 1;omega

/-- A bound on the right support, even a loose bound, suffices. -/
def scan (x : Row) : Nat → Nat
  | 0 => 0
  | n+1 => if x ↑(n+1:Nat) then n+1 else scan x n

theorem locate {r u : Nat} (e : Edge x ↑r) (a : r≤u) : scan x u=r := by
  induction u with
  | zero => rw [scan];omega
  | succ u ih =>
    rw [scan]
    by_cases p : r=u+1
    · rw [← p,e.1];rfl
    rw [e.2 _ (by omega)]
    exact ih (by omega)

def decode (x : Row) (bound : Nat) := read x (scan x bound)

theorem decoded {bound : Nat} (h : Rel s x) (b : ∀ i>↑bound, x i=false) :
    decode x bound=s := by
  have e := at_edge h
  have l : mark s≤bound := by
    by_cases g : mark s≤bound
    · exact g
    have r := b ↑(mark s) (by omega)
    rw [e.1] at r
    contradiction
  rw [decode,locate e l,readback h e]

theorem unique {s' : Config PC} (h : Rel s x) (g : Rel s' x) : s=s' :=
  (readback h (at_edge h)).symm.trans (readback g (at_edge h))

end Rule30.Two.Transfer
