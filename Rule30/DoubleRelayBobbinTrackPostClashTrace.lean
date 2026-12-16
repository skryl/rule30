import Rule30.DoubleRelayBobbinTrackPostClashResult
import Rule30.DoubleRelayBobbinTrackPostClashWalk

/-! Periodic western replacements cannot reproduce Bell's complete
two-cell traces. This includes arbitrary translations and delays,
or just one column if the eastern initial data are kept. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)
variable {y : Row} {d e : Int} {path : Nat → Int}

theorem infinite : ¬Finite (row h) := by
  rintro ⟨a,p,l,g⟩
  exact aperiodic h a p l g

theorem walk (g : Walk path) (f : Finite y) (s t : Nat) (b : Int) :
    ¬∀m,run (row h) (s+m) (path m)=run y (t+m) (b+path m) ∧
      run (row h) (s+m) (path m+1)=run y (t+m) (b+path m+1) :=
  fun r => infinite h (inherit g f s t b r)

theorem late (f : Finite y) (s t : Nat) (d e : Int) :
    ¬∀m,run (row h) (s+m) d=run y (t+m) e ∧
      run (row h) (s+m) (d+1)=run y (t+m) (e+1) :=
  fun r => infinite h (relay f s t r)

theorem single (f : Finite y) (d : Int) (keep : ∀i>d,row h i=y i) :
    ¬∀t,run (row h) t d=run y t d := by
  intro r
  apply late h f 0 0 d d
  exact fun m => ⟨r _,rightward keep r _ _ (by omega)⟩

theorem sensor (f : Finite y) (keep : ∀i>15,row h i=y i) :
    ∃t,run (row h) t 15≠run y t 15 := by
  apply Classical.byContradiction
  intro a
  exact single h f 15 keep (fun t => Classical.byContradiction (fun e => a ⟨t,e⟩))

theorem shifted (g : Walk path) (s t : Nat) (b : Int) (l : b+↑s<↑t) :
    ¬∀m,run (row h) (s+m) (path m)=run (row h) (t+m) (b+path m) ∧
      run (row h) (s+m) (path m+1)=run (row h) (t+m) (b+path m+1) :=
  fun r => infinite h (recurrence g s t b l r)

theorem nonrepeating (d : Int) (s p : Nat) (pos : 0<p) :
    ¬∀m,run (row h) (s+m) d=run (row h) (s+p+m) d ∧
      run (row h) (s+m) (d+1)=run (row h) (s+p+m) (d+1) := by
  simpa only [Int.zero_add] using shifted h (fixedWalk d) s (s+p) 0 (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
