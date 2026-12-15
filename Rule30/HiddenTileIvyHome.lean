import Rule30.HiddenTileIvyMotion

/-! Combine one raw Twig turn with a return of exactly 15976
sites. All four incoming packets finish at the original register.
Either occupied change is transported by the very same return. -/
namespace Rule30.HiddenTile.Ivy
open Willow (Slot encode)
open Twig (Map Strike)
open Two.Feedback.Five (Held)
open Fir (view)

def period : Nat := 194945
def turn (m : Map) (y : Row) := Twig.make id (loader 16999 m y)
def Home (x : Row) (i : Slot) (m : Map) (y : Row) := Held x (turn m y) (encode i)

variable {x y : Row} {j : Int} {i : Slot} {m : Map} {r : Bool} {d k : Nat}

theorem sourceSame (n : Nat)
    (h : ∀a,j+660+9*↑n≤a → a<0 → x a=y a) : source n m x j=source n m y j := by
  rw [source,source,arm,arm]
  split
  · apply Birch.sameUnder _ _ _ _ (by omega)
    intro b u v
    rw [target,target,view,view,panel,panel]
    split
    · rw [bottom,bottom]
      apply Birch.sameUnder _ _ _ _ (by omega)
      intro c e f
      rw [view,view]
      apply Twig.denseSame _ cmds.safe (by omega)
      intro p s t
      change -168+c+19*↑(2:Nat)≤p at s
      apply Twig.staticSame _ t
      intro a q g
      exact h _ (by unfold rail at e;omega) g
    rfl
  rfl

theorem loaderSame (n : Nat) (l : j<0)
    (h : ∀a,j+2469+9*↑n≤a → a<0 → x a=y a) : loader n m x j=loader n m y j := by
  apply Twig.staticSame _ l
  intro a p q
  apply Twig.opSame Twig.entry.safe q
  intro b v w
  change a+↑(19:Nat)≤b at v
  apply Twig.warmSame 800 w
  intro c u z
  rw [view,view]
  apply sourceSame n
  exact fun d e f => h _ (by omega) f

theorem turnSame (m : Map) (l : j<0)
    (h : ∀a,j+194945≤a → a<0 → x a=y a) : turn m x j=turn m y j := by
  apply Twig.makeSame id l
  intro a v w
  apply loaderSame _ w
  exact fun b p q => h _ (by omega) q

theorem Home.start (g : Home x i m y) : Twig.Turn x i id (loader 16999 m y) := g

theorem Home.output (g : Home x i m y) : Held (run x period) y (encode (m i)) := by
  have f : Flight (Twig.orbit x 1) 16999 i m y := ⟨by decide,g.start.output⟩
  have q := f.moved
  have e : view (run (Twig.orbit x 1) (1446+10*16999)) (↑(16999:Nat)-1023)=run x period := by
    funext a
    rw [Twig.orbit,Fir.view_run,←run_add,Twig.duration,Twig.shift,period,view,view]
    congr 1 <;> omega
  rwa [e] at q

theorem Home.edited (g : Home x (Willow.pair true r) m y) (s : Strike d k) :
    Held (Twig.change x d k period) y (encode (m (Willow.pair false r))) := by
  have f : Flight (view (Twig.change x d k Twig.duration) Twig.shift) 16999
      (Willow.pair false r) m y := ⟨by decide,g.start.veto s⟩
  have q := f.moved
  have l : 15977+d≤Twig.duration := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> decide
  have e : view (run (view (Twig.change x d k Twig.duration) Twig.shift) (1446+10*16999))
      (↑(16999:Nat)-1023)=Twig.change x d k period := by
    funext a
    rw [Fir.view_run,Twig.change,←Pine.afterEdit _ _ _ l,Twig.shift,view,view,
      show Twig.duration+(1446+10*16999)=period by decide,
      show (-15976:Int)+(↑(16999:Nat)-1023+a)=a by omega]
  rwa [e] at q

end Rule30.HiddenTile.Ivy
