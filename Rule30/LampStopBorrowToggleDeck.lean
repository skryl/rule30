import Rule30.LampStopBorrowToggleLink
import Rule30.LampStopBorrowToggleStream

/-!
Prepare each transition independently. A record in the program is a
pair of a current clock and a target word, both chosen using only that
instruction. They can be inconsistent with the preceding record's output
state. The Link hypothesis is precisely what makes the west independent
of the actual states in the execution.
-/
namespace Rule30.LampStop.Borrow.Toggle
open HiddenTile (Strip)
set_option Elab.async false
set_option maxHeartbeats 2600000

abbrev Deck := Nat → Word × Word

def face (w : Word) (x : Row) : Row := fun i =>
  if i< -23 then x i else if i≤0 then w.bits.testBit (i+23).toNat else false

def prepare (a : Word × Word) (x : Row) := plant a.1 (face a.2 x)

def stack (d : Deck) (n : Nat) : Nat → Row
  | 0 => fun _ => false
  | k+1 => prepare (d n) (stack d (n+1) k)

def stock (d : Deck) (n : Nat) : Row :=
  fun i => stack d n ((-i).toNat/24+1) i

def Aligned (d : Deck) (f : Source) :=
  ∀n,Link (d n).1 (f n) (d n).2 (f (n+1))

variable {w a b c : Word} {d : Deck} {f : Source} {m n p : Nat}
  {i : Int} {x y : Row}

theorem face_sites (w : Word) (x : Row) : Strip (face w x) (-23) 24 w.bits := by
  intro k h
  rw [face,if_neg (by omega),if_pos (by omega),show (-23+↑k+23:Int).toNat=k by omega]

theorem near (h : Strip x (-23) 24 w.bits) (l : -23≤i) (r : i≤0) :
    x i=w.bits.testBit (i+23).toNat := by
  have z := h (i+23).toNat (by omega)
  rwa [show -23+↑(i+23).toNat=i by omega] at z

theorem identical (e : a.code=b.code) : Link a b c c := by
  intro x y r s h i l
  have m := localize a i (x:=x) (y:=y) (by
    intro k _ u
    by_cases g : k< -23
    · exact h k g
    rw [near r (by omega) u,near s (by omega) u])
  have q : a.clock=b.clock := by funext t;rw [Word.clock,Word.clock,e]
  rw [m,plant,plant,if_pos l,if_pos l,q]

theorem constant (w : Word × Word) (h : ∀k,i+24≤k → k≤0 → x k=y k) :
    prepare w x i=prepare w y i := by
  apply localize
  intro k b l
  rw [face,face]
  split
  · exact h _ b l
  rfl

theorem stable (d : Deck) (n r s : Nat) (i : Int)
    (l : i≤0) (a : 0<i+24*↑r) (b : 0<i+24*↑s) :
    stack d n r i=stack d n s i := by
  induction r generalizing s n i with
  | zero => omega
  | succ r ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [stack,stack]
      exact constant (d n) (fun k h e => ih _ _ _ e (by omega) (by omega))

theorem ready (d : Deck) (n : Nat) : Fits (stock d n) (prepare (d n) (stock d (n+1))) := by
  intro i l
  rw [stock,stack]
  apply constant
  intro k b u
  exact stable _ _ _ _ _ u (by omega) (by omega)

theorem Aligned.join (h : Aligned d f) (n : Nat) :
    Fits (face (f n) (stock d n)) (plant (f n) (face (f (n+1)) (stock d (n+1)))) := by
  intro i l
  rw [face]
  split
  · rename_i a
    rw [ready d n i l,prepare]
    exact h n _ _ (face_sites _ (stock d (n+1))) (face_sites _ (stock d (n+1))) (fun k g => by
      rw [face,face,if_pos g,if_pos g]) i a
  · rename_i a
    rw [plant,if_neg a]

theorem Aligned.run (h : Aligned d f) (v : Legal f) (s : Fits x (face (f 0) (stock d 0))) (n : Nat) :
    Fits (Rule30.run x (24*n)) (face (f n) (stock d n)) := by
  induction n with
  | zero => simpa [Rule30.run] using s
  | succ n ih =>
    rw [Nat.mul_succ,run_add]
    exact step (fun i l => (ih i l).trans (h.join n i l)) (v n)

theorem sameStock (h : ∀k,d (n+k)=d (m+k)) : stock d n=stock d m := by
  have q (r : Nat) : stack d n r=stack d m r := by
    induction r generalizing n m with
    | zero => rfl
    | succ r ih =>
      rw [stack,stack,show d n=d m from h 0,ih (n:=n+1) (m:=m+1)]
      exact fun k => by simpa [Nat.add_assoc,Nat.add_comm 1] using h (k+1)
  funext i
  rw [stock,stock,q]

theorem Aligned.fixed (h : Aligned d f) (v : Legal f)
    (l : 0<p) (e : ∀k,n≤k → d (k+p)=d k) :
    ∃b q : Nat,0<q ∧ b+q≤3^(24*(n+p)) ∧
      ∀i : Int,i≤ -48-↑b → stock d 0 (i-↑q)=stock d 0 i := by
  let y := face (f 0) (stock d 0)
  have first : Fits y (face (f 0) (stock d 0)) := fun _ _ => rfl
  have g : ∀k,n≤k → ∀i : Int,i≤ -24 → Rule30.run y (24*(k+p)) i=Rule30.run y (24*k) i := by
    intro k r i u
    have z : stock d (k+p)=stock d k := sameStock (fun a => by
      rw [show k+p+a=k+a+p by omega,e _ (by omega)])
    rw [h.run v first (k+p) i (by omega),h.run v first k i (by omega),
      face,face,if_pos (by omega),if_pos (by omega),z]
  obtain ⟨b,q,a,c,t⟩ := Periodic.clocks (by decide : 0<24) l g
  refine ⟨b,q,a,c,?_⟩
  intro i r
  have u := t i (by omega)
  unfold y face at u
  rwa [if_pos (by omega),if_pos (by omega)] at u

end Rule30.LampStop.Borrow.Toggle
