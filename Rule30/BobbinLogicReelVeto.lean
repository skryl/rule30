import Rule30.BobbinLogicReelResume
import Rule30.ForwardLoomBobbinSpoolErase

/-! A diagnostic on a real generated high. Clearing just the final pulse
of the first lane at any completed round reduces the eventual selector
by one. The omitted high lies beyond the inherited part of that lane. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Reel
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false

theorem clear {xs ys : Tape} {r q : Digit} {w : Word} {t : Nat}
    (h : scan (phase t) w = ⟨q,xs ++ r :: ys⟩) :
    ∃ a b, w = a ++ true :: b ∧ (scan (phase t) a).ones = xs ∧ phase (t+a.length) = r ∧
      scan (phase t) (a ++ false :: b) = ⟨q,xs ++ ys⟩ := by
  obtain ⟨a,b,e,f,g⟩ := Spool.site (xs:=xs) (ys:=ys) (r:=r) (congrArg State.ones h)
  refine ⟨a,b,e,f,g,?_⟩
  rw [e,scan.append,scan.write,f,g] at h
  have p : (scan (r+1) b).write = q := congrArg State.write h
  have l : (scan (r+1) b).ones = ys := by
    have i : xs ++ r :: (scan (r+1) b).ones = xs ++ r :: ys := congrArg State.ones h
    exact (List.cons.inj (List.append_cancel_left i)).2
  rw [scan.append,scan.write,f,g]
  change State.mk (scan (r+1) b).write (xs ++ (scan (r+1) b).ones) = _
  rw [p,l]

def boundary (x : Word) (k : Nat) := stamp x (2+6*k)
def hit (k j m : Nat) (w : Tape) := leftAt (k+1) j w ++ ticks 1 (m+3*k+2)

theorem missing (k j m n : Nat) (w : Tape) :
    let x := trial (k+1+j) w m n
    let t := boundary x (k+1)
    ∃ a b, line source x t = a ++ true :: b ∧
      (scan (phase t) a).ones = hit k j m w ∧ phase (t+a.length) = 1 ∧
      scan (phase t) (a ++ false :: b) = stage (k+1) j (m+3*k+2) (n+3*(k+1)) w := by
  let y := trial (k+1+j) w m n
  let u := boundary y (k+1)
  let rest := west ++ ticks 2 (n+3*(k+1)) ++ east ++ rightAt (k+1) j
  have b : scan (phase u) (line source y u) = ⟨4,hit k j m w ++ 1::rest⟩ := by
    have h := intermediate (k+1+j) m n (k+1) w (by omega)
    change scan (phase u) (line source y u) = _ at h
    rw [h,show m+3*(k+1)=m+3*k+2+1 by omega,pair,ticks_add 1]
    simp only [hit,leftAt,rightAt,rest,List.append_assoc,show ticks 1 1=[1] by rfl,
      List.singleton_append,List.cons_append,List.nil_append]
  simpa only [hit,stage,pair,rest,List.append_assoc,y,u] using clear b

def rerun (t : Nat) (a b : Word) := zeros t ++ (a ++ false :: b)

/-- The zero prefix gives the edited tape exactly the old absolute phase
at the intervention. The two replays can take different times afterward. -/
theorem diagnostic (k j m n : Nat) (w : Tape) :
    let x := trial (k+1+j) w m n
    let t := boundary x (k+1)
    ∃ a b, line source x t = a ++ true :: b ∧
      (scan (phase t) a).ones = hit k j m w ∧ phase (t+a.length) = 1 ∧
      line source (rerun t a b) t = a ++ false :: b ∧
      read (rerun t a b) (Spool.onwards (rerun t a b) t (6*j+50)) =
        ⟨phase (total (k+1+j) m n - 1),w⟩ := by
  obtain ⟨a,b,p,q,r,h⟩ := missing k j m n w
  let x := trial (k+1+j) w m n
  let t := boundary x (k+1)
  have e := Spool.restart (a ++ false :: b) t (6*j+50)
  refine ⟨a,b,p,q,r,e.1,?_⟩
  change scan (phase t) (a ++ false :: b) = _ at h
  dsimp only [rerun]
  rw [e.2,h,resume]
  rw [show total j (m+3*k+2) (n+3*(k+1)) = total (k+1+j) m n - 1 by unfold total; omega]

/-- The identical test word now sees the preceding residue. This can
reverse actual exhaustion, even when both initial lanes were empty. -/
theorem veto (k j m n : Nat) (f : Digit → Bool) :
    let w := mask (index f)
    let x := trial (k+1+j) w m n
    let t := boundary x (k+1)
    ∃ a b, line source x t = a ++ true :: b ∧
      (scan (phase t) a).ones = hit k j m w ∧ phase (t+a.length) = 1 ∧
      line source (rerun t a b) t = a ++ false :: b ∧
      ((∃ i, line source x i = []) ↔ f (phase (total (k+1+j) m n)) = true) ∧
      ((∃ i, line source (rerun t a b) i = []) ↔
        f (phase (total (k+1+j) m n - 1)) = true) := by
  let w := mask (index f)
  let x := trial (k+1+j) w m n
  let t := boundary x (k+1)
  obtain ⟨a,b,e,g,h,d⟩ := missing k j m n w
  refine ⟨a,b,e,g,h,(Spool.restart _ _ 0).1,verdict ..,?_⟩
  change scan (phase t) (a ++ false :: b) = _ at d
  change (∃ i, line source (rerun t a b) i = []) ↔ _
  rw [halt,rerun,show (0 : Digit) = phase 0 by rfl,Fifo.skip,Nat.zero_add,d,
    verdictAt,show total j (m+3*k+2) (n+3*(k+1)) = total (k+1+j) m n - 1 by unfold total; omega]

end Rule30.ForwardLoom.Bobbin.Fifo.Reel
