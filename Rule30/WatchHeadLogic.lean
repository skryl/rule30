import Rule30.WatchHeadProcessor

/-!
A particular remote command carries an independent operand intact into
the second visit to the selector. Both data bits then participate in
a third visit. No writes or inspections are supplied between visits.
-/
namespace Rule30.HeadDispatch
open Packet (Has evolve agree)
open Plan.Packed (join)
open Switch (triple triple_bits)

def Slice (x : Row) (j : Int) (a b c : Bool) :=
  x j=a ∧ x (j+1)=b ∧ x (j+2)=c

variable {x : Row} {j : Int} {a b c d : Bool}

theorem Slice.packed (h : Slice x j a b c) : Has x j 3 (triple a b c) := by
  intro i hi
  obtain ⟨u,v,w⟩ := triple_bits a b c
  have : i=0 ∨ i=1 ∨ i=2 := by omega
  rcases this with rfl|rfl|rfl
  · rw [u,Int.natCast_zero,Int.add_zero,h.1]
  · rw [v,Int.natCast_one,h.2.1]
  rw [w,show ↑(2:Nat)=(2:Int) by decide,h.2.2]

theorem slice_of_packed (h : Has x j 3 (triple a b c)) : Slice x j a b c := by
  obtain ⟨u,v,w⟩ := triple_bits a b c
  rw [h _ (by decide),Int.natCast_zero,Int.add_zero] at u
  rw [h _ (by decide),Int.natCast_one] at v
  rw [h _ (by decide),show ↑(2:Nat)=(2:Int) by decide] at w
  exact ⟨u,v,w⟩

/-- The eight leading bits of the incoming command after each
positive multiple of eight ticks. -/
def lead (d : Bool) : Nat := if d then 123 else 19

private def slide (u : Nat) := evolve (join 1 16 0 u) 8

private theorem encode : ∀ d : Bool, ∀ u : Fin 32,
    agree 8 (slide (join 1 3 (triple true d true) u.val)) (lead d)=true := by
  decide +kernel

private theorem cycle : ∀ d : Bool, agree 8 (slide (lead d)) (lead d)=true := by
  decide +kernel

private theorem flat (x : Row) (s : Nat) (k : Int)
    (z : ∀ i, k-↑s≤i → i≤k+↑s → x i=false) : run x s k=false := by
  induction s generalizing k with
  | zero => exact z _ (by omega) (by omega)
  | succ s ih =>
    rw [run,step,ih _ (fun i l r => z i (by omega) (by omega)),
      ih _ (fun i l r => z i (by omega) (by omega)),
      ih _ (fun i l r => z i (by omega) (by omega))]
    rfl

private theorem move {s u v : Nat} {k : Int}
    (h : Has (run x s) k 8 u)
    (z : ∀ i, k-16-↑s≤i → i<k+↑s → x i=false)
    (e : agree 8 (slide u) v=true) :
    Has (run x (s+8)) (k-8) 8 v := by
  have b : Has (run x s) (k-16) 16 0 := by
    intro i hi
    rw [flat _ _ _ (fun j l r => z j (by omega) (by omega))]
    simp
  rw [←show k-16+↑(16:Nat)=k by omega] at h
  have y := ((b.append h).after 8 (m:=8) (by decide)).replace (Nat.le_refl _) e
  rwa [←run_add,show k-16+↑(8:Nat)=k-8 by omega] at y

/-- At any distance the first three command bits determine the
first eight incoming bits, regardless of the rest of the memory. -/
theorem incoming (m : Nat) (pos : 0<m)
    (z : ∀ i, j-16*↑m≤i → i<j → x i=false)
    (h : Slice x j true d true) :
    Has (run x (8*m)) (j-↑(8*m:Nat)) 8 (lead d) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases a : m=0
    · subst m
      obtain ⟨u,v⟩ := Switch.packed x (j+↑(3:Nat)) 5
      have k := move (s:=0) (x:=x) (h.packed.append v)
        (fun i l r => z i (by omega) (by omega)) (encode d u)
      exact k
    have b := ih (by omega) (fun i l r => z i (by omega) r)
    rw [Nat.mul_succ,show j-↑(8*m+8:Nat)=j-↑(8*m:Nat)-8 by omega]
    exact move b (fun i l r => z i (by omega) (by omega)) (cycle d)

/-- Packed update of one selector word. -/
def turn (u : Nat) := evolve (join 1 6 35 u) 5

private theorem visit {n r w : Nat} (h : Header x j)
    (u : Has x j n w) (fits : r+10≤n+6) :
    Has (run x 5) (j-1) r (turn w) := by
  rw [←show j-6+↑(6:Nat)=j by omega] at u
  have z := (Has.append h u).after 5 (m:=r) (by omega)
  rwa [show j-6+↑(5:Nat)=j-1 by omega] at z

def seed (a d : Bool) := join 1 1 a.toNat (lead d)

private theorem visits : ∀ a d : Bool, ∀ u : Fin 4,
    let w := turn (join 1 9 (seed a d) u.val)
    agree 3 w (triple (!a) a d)=true ∧
    agree 3 (turn w) (triple (a || !d) (!a && d) (a && d))=true := by
  decide +kernel

theorem Ready.logic (h : Ready x j) (v : Has x j 9 (seed a d)) :
    Slice (run x 5) (j-1) (!a) a d ∧
    Slice (run x 10) (j-2) (a || !d) (!a && d) (a && d) ∧
    run x 15 (j-3)=(!(a && d)) := by
  obtain ⟨u,q⟩ := Switch.packed x (j+↑(9:Nat)) 2
  obtain ⟨b,c⟩ := visits a d u
  have t := visit h.header (v.append q) (r:=7) (by decide)
  have r : Ready (run x 5) (j-1) := by
    intro i
    rw [show j-1-1-↑i=j-6-1-↑i+↑(5:Nat) by omega]
    exact h.next i
  have w := (visit r.header t (r:=3) (by decide)).replace (Nat.le_refl _) c
  rw [←run_add,show j-1-1=j-2 by omega] at w
  have l := slice_of_packed w
  refine ⟨slice_of_packed (t.replace (by decide) b),l,?_⟩
  have k := (h.branch 2 (by decide)).2
  change run x 15 (j-2-1)=(!(run x 10 (j-2) && run x 10 (j-2+2))) at k
  rw [l.1,l.2.2,show j-2-1=j-3 by omega] at k
  rw [k]
  cases a <;> cases d <;> rfl

namespace Input
variable (p : Input)

theorem operand (r : p.route=false) (v : p.invert=true) :
    Has (run p.row p.ticks) 0 9 (seed p.near p.far) := by
  obtain ⟨a,b,c,d,e⟩ := p.data
  have k : run p.row p.ticks 0=p.near := by
    have u := HeadBoundary.clear p.length p.channel
    rw [show p.start+↑p.ticks=0 by unfold start;omega,
      show p.start+2*↑p.ticks=p.target by unfold target start;omega,a,b,r] at u
    simpa using u
  have y : Has (run p.row p.ticks) 0 1 p.near.toNat := by
    intro i hi
    rw [show i=0 by omega,Int.natCast_zero,Int.add_zero,k]
    cases p.near <;> rfl
  have s : Slice p.row (p.target+1) true p.far true :=
    ⟨c.trans v,by rw [show p.target+1+1=p.target+2 by omega,d],
      by rw [show p.target+1+2=p.target+3 by omega,e]⟩
  have z : ∀ i, p.target+1-16*↑p.delay≤i → i<p.target+1 → p.row i=false := by
    intro i l u
    by_cases q : i=p.target
    · exact q ▸ b.trans r
    apply p.channel
    all_goals unfold start target ticks at *;omega
  have w := incoming p.delay p.pos z s
  rw [show p.target+1-↑(8*p.delay:Nat)=0+↑(1:Nat) by unfold target ticks;omega] at w
  exact y.append w

/-- The command (0,1,d,1) admits every near and far datum and every
trailing word. The first gate complements the near bit while leaving
both old operands available. The second selects according to the near
bit. The third computes NAND of the two independent data bits. -/
theorem logic (r : p.route=false) (v : p.invert=true) :
    Slice (run p.row (p.ticks+5)) (-1) (!p.near) p.near p.far ∧
    Slice (run p.row (p.ticks+10)) (-2) (p.near || !p.far)
      (!p.near && p.far) (p.near && p.far) ∧
    run p.row (p.ticks+15) (-3)=(!(p.near && p.far)) := by
  rw [run_add,run_add,run_add]
  exact p.ready.logic (p.operand r v)

end Input
end Rule30.HeadDispatch
