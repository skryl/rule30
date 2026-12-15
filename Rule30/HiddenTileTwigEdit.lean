import Rule30.HiddenTileTwigRun

/-! Compare an ordinary run with a single change at a real
writer or generated child. The unchanged second slot stays live
through all later control maps. -/
namespace Rule30.HiddenTile.Twig
open Willow (Slot pair older newer encode)
open Fir (view)
open Spruce (reader)
open Birch (At)

def tick (k d : Nat) := 23509*k+(15977+d)
def site (k j : Nat) : Int := -15976*↑k-15913+↑j
def veto (x : Row) (k d j : Nat) := Alder.change x (tick k d) (site k j)
def resume (x : Row) (k d j : Nat) := view (veto x k d j (23509*(k+1))) (-15976*↑(k+1:Nat))
def reset (f : Feed) (n : Nat) (i : Slot) (k : Nat) :=
  f (n+k) (pair false (newer (state f n i k)))

variable {x : Row} {p : Supply} {f : Feed} {n k d j : Nat} {i : Slot}

theorem Aligned.contacts (g : Aligned x p n i) (h : Covers p f n (k+1))
    (a : marked x k) :
    At reader (window x k) 0 0 [] 0 29 ∧
    At reader (window x k) 49 3 [] 98 122 ∧
    run (Mast.flip (window x k) 29) 98 122=false ∧
    ¬reader.Mark 2 1 (Ruler.frame (Mast.flip (window x k) 29) 98) := by
  have w := (g.command h).1
  rw [(g.command h).2.2.2.mp a] at w
  exact ⟨w.writerSite,w.childSite,w.vetoBit,w.veto⟩

theorem shifted (x : Row) (k d j t : Nat) :
    change (orbit x k) d j t=view (veto x k d j (23509*k+t)) (-15976*↑k) := by
  rw [change,orbit,duration,shift,veto,tick,site,Alder.resume,Willow.view_change,
    show (-15976:Int)*↑k-15913+↑j- -15976*↑k= -15913+↑j by omega]

theorem restarted (x : Row) (k d j : Nat) :
    resume x k d j=view (change (orbit x k) d j duration) shift := by
  funext a
  rw [resume,shifted,duration,Nat.mul_succ,view,view,view,shift]
  congr 1;omega

theorem Aligned.changed (g : Aligned x p n i) (h : Covers p f n (k+1))
    (a : marked x k) (s : Strike d j) :
    Aligned (resume x k d j) p (n+k+1) (reset f n i k) := by
  have m := (g.command h).2.2.2.mp a
  have w := g.atTurn h
  have eq : state f n i k=pair true (newer (state f n i k)) := by
    rw [←m,pair.restore]
  rw [eq] at w
  rw [restarted]
  exact w.veto s

theorem Aligned.later (g : Aligned x p n i) {u : Nat} (h : Covers p f n (k+1+u))
    (a : marked x k) (s : Strike d j) :
    Aligned (orbit (resume x k d j) u) p (n+k+1+u)
      (state f (n+k+1) (reset f n i k) u) :=
  (g.changed (f:=f) (fun r v b => h _ v (by omega)) a s).after
    (fun r v b => h _ (by omega) (by omega))

theorem resume.run (x : Row) (k d j u : Nat) (s : Strike d j) :
    Rule30.run (resume x k d j) u=
      view (veto x k d j (23509*(k+1)+u)) (-15976*↑(k+1:Nat)) := by
  have l : tick k d≤23509*(k+1) := by
    unfold tick;rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  rw [resume,Fir.view_run,veto,←Pine.afterEdit _ _ _ l]

theorem resume.orbit (x : Row) (k d j u : Nat) (e : Strike d j) :
    Twig.orbit (resume x k d j) u=
      view (veto x k d j (23509*(k+1+u))) (-15976*↑(k+1+u:Nat)) := by
  funext a
  rw [Twig.orbit,duration,shift,resume.run _ _ _ _ _ e,Nat.mul_add]
  simp only [view]
  congr 1 <;> omega

end Rule30.HiddenTile.Twig
