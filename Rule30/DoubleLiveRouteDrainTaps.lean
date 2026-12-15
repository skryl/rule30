import Rule30.DoubleLiveRouteWrite

/-!
A 128-tick frame. X uses the second slot and Y duplicates its bead
across both. One fixed site reads the following Y bead at launch.
The same Y test is still visible when X arrives at site 1. Six ticks
later that site records which instruction must run next.
-/
namespace Rule30.Two.Drain
open Double.Live

private def ref (p q : Bool) :=
  level (fun k => decide (k=1) && p) (fun k => if k<2 then true else q)

private def peek (f : Train) (t d : Nat) :=
  (pack (fun i => f (t+i)) d).headD false

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem look : ∀ p q : Bool,
    peek (ref p q) 0 187=(!q) ∧ peek (ref p q) 122 65=q := by decide +kernel

variable {b c : Train} {z : Row}

theorem taps (h : Fits z b c)
    (a : b 0=false) (d : b 2=false) (u : c 0=true) (v : c 1=true) :
    z (-187)=(!c 2) ∧ run z 122 (-65)=c 2 := by
  let f := ref (b 1) (c 2)
  have e (t i : Nat) (l : t+i≤187) : run z t (-↑i)=peek f t i := by
    rw [h.west_at,peek,pack_eq,List.ofFn_succ]
    change west (level b c) i t=west (fun k => f (t+k)) i 0
    apply west_congr
    intro j g
    rw [Nat.zero_add]
    rcases show (t+j)/64=0 ∨ (t+j)/64=1 ∨ (t+j)/64=2 by omega with r|r|r <;>
      simp [level,ref,f,r,a,d,u,v]
  have s := look (b 1) (c 2)
  exact ⟨(e 0 187 (by decide)).trans s.1,(e 122 65 (by decide)).trans s.2⟩

private def trial (p : Bool) : Nat → Nat → Bool
  | 0, 0 => !p
  | 0, j+1 => decide ((j+1)%2=0)
  | t+1, 0 => decide (t≠1)
  | t+1, j+1 => localRule (trial p t j) (trial p t (j+1)) (trial p t (j+2))

private theorem model (h : Fits z b c) (n : Nat) (v : c n=true)
    (k i : Nat) (small : k≤7) (l : k+i≤8) :
    run z (64*n+57+k) i=trial (b n) k i := by
  induction k generalizing i with
  | zero =>
    cases i with
    | zero => exact (h.heads n).1
    | succ i =>
      let w := run z (64*n+12)
      have high (t : Nat) (a : t<45) : run w t 0=true := by
        unfold w
        rw [← run_add,h.emit,level_high _ _ (by omega) (by omega)]
      have f := Double.Pulse.five_pairs high (i/2) 45 (by omega) (by decide)
      unfold w at f
      rw [← run_add,show 64*n+12+45=64*n+57+0 by omega] at f
      rw [trial]
      by_cases a : (i+1)%2=0
      · rw [decide_eq_true a,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+2 by omega]
        exact f.2
      rw [decide_eq_false a,show (↑(i+1:Nat):Int)=2*↑(i/2:Nat)+1 by omega]
      exact f.1
  | succ k ih =>
    cases i with
    | zero =>
      rw [Int.natCast_zero,h.emit,trial]
      by_cases a : k=1
      · rw [show 64*n+57+(k+1)=64*n+59 by omega,level_c,v,a];rfl
      rw [level_high _ _ (by omega) (by omega),decide_eq_true a]
    | succ i =>
      rw [Nat.add_succ,run,step,show (↑(i+1:Nat):Int)-1=↑i by omega,
        show (↑(i+1:Nat):Int)+1=↑(i+2:Nat) by omega,
        ih _ (by omega) (by omega),ih _ (by omega) (by omega),ih _ (by omega) (by omega),trial]

/-- The bit consumed at site one is still present six ticks later.
It now has the polarity used to distinguish the two next PCs. -/
theorem carry (h : Fits z b c) (n : Nat) (v : c n=true) :
    run z (64*n+64) 1=(!b n) := by
  have s : ∀ p, trial p 7 1=(!p) := by decide +kernel
  exact (model h n v 7 1 (by decide) (by decide)).trans (s _)

theorem head (h : Fits z b c) : z 0=true ∧ z (-1)=false ∧ z (-59)=c 0 := by
  refine ⟨h 0,h 1,(Route.raw h).2.1⟩

theorem active (h : Fits z b c) (v : c 1=true) :
    run z 122 0=true ∧ run z 122 (-1)=true := by
  have f := h.west_at 122 1
  rw [west,level_high (t:=122) _ _ (by decide) (by decide),
    show 122+1=64*1+59 by decide,level_c,v] at f
  exact ⟨(h.emit 122).trans (level_high _ _ (by decide) (by decide)),f⟩

end Rule30.Two.Drain
