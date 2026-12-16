import Rule30.PentaTollPrint

/-! A write to just one generated cell controls just that report.
All already printed digits, and every earlier and later verdict,
are unaffected. -/
namespace Rule30.Penta.Toll.Chart
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
open Binary (state)
set_option Elab.async false

def suffix (z : Nat → Table) (v : Data) (i : Nat) (c : Bool) : Nat → Five.State
  | 0 => state c
  | k+1 => state ((z (i+1+k)).flag (v (i+1+k)))

theorem restores (z : Nat → Table) (v : Data) (i : Nat) (c : Bool) :
    Runs (prog z v) (i+1) (suffix z v i c) := by
  intro k
  rw [suffix]
  cases k
  · exact Wire.carries ((z (i+1+0)).done (v (i+1+0)) c)
  next k => exact Wire.carries ((z (i+1+(k+1))).done (v (i+1+(k+1))) ((z (i+1+k)).flag (v (i+1+k))))

theorem history (z : Nat → Table) (v : Data) (i : Nat) (c : Bool) (k : Nat) :
    redirected (reg z v) i (suffix z v i c) k=state (if k=i then c else (z k).flag (v k)) := by
  rw [redirected]
  by_cases a : k<i
  · rw [if_pos a,if_neg (by omega),reg]
  rw [if_neg a]
  by_cases b : k=i
  · rw [if_pos b,b,Nat.sub_self,suffix]
  obtain ⟨j,rfl⟩ : ∃j,k=i+1+j := ⟨k-(i+1),by omega⟩
  rw [if_neg (by omega),show i+1+j-i=j+1 by omega,suffix]

theorem edit (z : Nat → Table) (v : Data) (i : Nat) (c : Bool) (t : Nat) :
    let m := Wire.movie (board z v) i c
    (plate.fires (m t) ↔ ∃k,t=anchor k ∧ (if k=i then c else (z k).flag (v k))=true) ∧
    (sparse m t ↔ plate.fires (m t)) ∧ (matchAt m t ↔ plate.fires (m t)) := by
  have a := (z i).done (v i) (prior z v i)
  rw [←earlier] at a
  have h := Wire.redirect (starts z v) (runs z v) (i:=i) (d:=(z i).front (v i))
    rfl a (c:=c) rfl (restores z v i c)
  have b := h.spatial t
  refine ⟨?_,(h.screen.taps t).trans b.symm,(h.screen.vertical t).trans b.symm⟩
  rw [b]
  simp only [history,Binary.marked]

theorem unchanged (z : Nat → Table) (v : Data) (i : Nat) (c : Bool) :
    let m := Wire.movie (board z v) i c
    (List.range 62).map (fun k => m (period*i+time k) (pos k))=written (z i).codes (v i) := by
  have a := (physical z v i).2.2.2.1
  dsimp only
  rw [←a,vector]
  refine List.map_congr_left ?_
  intro j l
  rw [List.mem_range] at l
  rw [Wire.movie,if_pos (by unfold Wire.date Wire.tick time;omega),←run_add]

end Rule30.Penta.Toll.Chart
