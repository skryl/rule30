import Rule30.BobbinLogicReturnCyclerTwinStreamRate

/-! Size of the actual binary input. For a fixed continuation it is
at most linear in seed length plus quartic in initial stream length,
times a quintic in the number of future tests. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def scale (k : Nat) := (20*k+5)*(30*(5*k+1)^3+30*1643)

theorem estimatePrice (t : Template) (r k : Nat) :
    estimate r k t≤(5*r+scale k)*weight t := by
  induction t with
  | text u =>
    have e : Stream.allowance (Parallel.reserve u) (5*k)≤
        (30*(5*k+1)^3+30*1643)*(u.length+1) := by
      rw [Stream.allowance,Parallel.reserveSize,Nat.add_mul,Nat.mul_succ (30*(5*k+1)^3) u.length,
        Nat.mul_succ (30*1643) u.length]
      omega
    rw [estimate,weight]
    apply Nat.le_trans (Nat.mul_le_mul_left _ e)
    rw [←Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)
  | copy =>
    rw [estimate,weight,Nat.mul_one]
    exact Nat.le_add_right _ _
  | append _ _ i j =>
    rw [estimate,weight,Nat.mul_add]
    exact Nat.add_le_add i j

def limit (t : Template) (r k n : Nat) :=
  (5*r+scale k)*fee t n+(20*k+5)*Stream.allowance [] (5*k)

theorem polynomial (t : Template) (l : Tape) (v w : Word) :
    (input t l v w).length≤limit t v.length w.length l.length := by
  rw [input,build,List.length_append,limit]
  have i := Nat.le_trans (rawSize v w (setup l t)) (estimatePrice ..)
  exact Nat.add_le_add (Nat.le_trans i (Nat.mul_le_mul_left _ (setupPrice l t)))
    (piecesRoom [] w (by omega))

theorem plain (l : Tape) (v w : Word) :
    let x := input .copy l v w
    x.length≤limit .copy v.length w.length l.length ∧
    Fifo.read x (stamp x (time w l))=⟨0,bank (answer (run v w) l)⟩ := by
  refine ⟨polynomial ..,?_⟩
  dsimp only
  rw [Fifo.exact,launch]
  rfl

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Stream.Parallel.Switch.Store
