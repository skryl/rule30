import Rule30.DoubleLiveCycleBranch

/-!
Read the first pair of transfers with the same mass parameter as the
moving continuation. The register split, past labels and elapsed time
are unnecessary. Only one finite snapshot is used.
-/
namespace Rule30.Two.LiveCycle
open Double.Live

def unpack (n : Nat) (s : Config Transfer.PC) : Config Transfer.PC :=
  let q := s.pc
  match q with
  | .drain => ⟨q,s.x,n-s.x⟩
  | .addY => ⟨q,s.x,n-s.x-1⟩
  | .back _ => ⟨q,n-s.y,s.y⟩
  | .addX _ => ⟨q,n-s.y-1,s.y⟩
  | .grow | .stop => ⟨q,n,0⟩

def snapshot (n : Nat) (x : Row) := unpack n (Transfer.read x (64*n))

private theorem clipped (f : Nat → Bool) (k n : Nat) (a : k≤n) :
    Transfer.find f k=min k (Transfer.find f n) := by
  induction k generalizing f n with
  | zero => simp [Transfer.find]
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Transfer.find,Transfer.find]
      split
      · simp
      rw [ih _ n (by omega)]
      omega

private theorem count_clipped (x : Row) (d k n : Nat) (a : k≤n) :
    Transfer.count x d k=min k (Transfer.count x d n) := clipped _ k n a

variable {s : Config Transfer.PC} {x y : Row}

private theorem same_count {d n j : Nat} (g : Transfer.count x d n=j)
    (k : Nat) (a : k≤n) (b : j≤k) : Transfer.count x d k=j := by
  rw [count_clipped x d k n a,g,Nat.min_eq_right b]

private theorem first_read (h : Transfer.Rel s x) : snapshot (mass s) x=s := by
  have g := Transfer.readback h (Transfer.at_edge h)
  rw [snapshot,Transfer.read,Transfer.label h]
  rw [Transfer.read,Transfer.label h] at g
  obtain ⟨q,i,j⟩ := s
  cases q with
  | grow | stop =>
    cases h <;> rfl
  | _ =>
    simp only [Transfer.registers,Transfer.mark,Config.mk.injEq,true_and] at g
    simp only [unpack,Transfer.registers,mass,Nat.mul_div_cancel_left _ (by decide : 0<64)]
    first
    | rw [same_count g.1 _ (by omega) (by omega)]
    | rw [same_count g.2 _ (by omega) (by omega)]
    congr 1 <;> omega

theorem Front.read (h : Front s x) : snapshot (mass s) x=s := by
  have g := h.label
  cases h with
  | @carry x y b c t hx hy p =>
    have e (d k : Nat) : Transfer.count (run x t) d k=Transfer.count (run y t) d k := by
      unfold Transfer.count
      congr 1
      funext n
      rw [← run_add,← run_add,hx.emit,hy.emit]
    have a := first_read p
    rw [snapshot,Transfer.read,g]
    rw [snapshot,Transfer.read,Transfer.label p] at a
    simp only [Transfer.registers.eq_def,e]
    simpa only [Transfer.registers.eq_def] using a

theorem Front.cropped (h : Front s x)
    (e : ∀ i : Int, -↑(64*mass s:Nat)-120≤i → i≤↑(64*mass s:Nat)+120 → x i=y i) :
    snapshot (mass s) y=s := by
  rw [snapshot,← Transfer.read_congr e]
  exact h.read

end Rule30.Two.LiveCycle
