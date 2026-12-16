import Rule30.PentaTollStationRun

/-! A spatial match before an admission cannot create a false
alarm even if the admission changes later cells of its temporal
light cone. It suffices to certify the current departure and a
possible *unmodified* next departure. -/
namespace Rule30.Penta.Toll.Station
open Rule30.Two.Feedback hiding period
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable {l : Line} {x y z : Row} {c : Cards} {v : Values} {k : Nat} {a b : Five.State}

private def pair (x : Row) (j : Nat) := run x (if j<2*period then j else j%period)
private def label (a b : Five.State) (k : Nat) := if k=1 then b else a

private theorem window (x : Row) (k j : Nat) (u : j≤53082) :
    pair x (depart k+j)=run (pair x (depart k)) j := by
  rw [pair,pair,←run_add]
  apply congrArg (run x)
  unfold depart period
  split <;> split <;> omega

theorem localMatch (q : Boarding (drift x 10270 (-4740)) y a)
    (r : Boarding (drift (run x period) 10270 (-4740)) z b)
    (w : k<period) (e : plate.fires (run x k)) : k=11235 ∧ a=2 := by
  have h : Screen (pair x) (label a b) := by
    refine ⟨?_,window x⟩
    intro i
    rw [pair,label]
    by_cases g : i=1
    · subst i
      rw [if_pos rfl,if_pos (by unfold depart period;decide),
        show depart 1=period+10270 by unfold depart period;decide,run_add]
      exact ⟨z,r⟩
    rw [if_neg g,show (if depart i<2*period then depart i else depart i%period)=10270 by
      unfold depart period;split <;> omega]
    exact ⟨y,q⟩
  have t : matchAt (pair x) k := by
    have u := (fixedWord x k).mpr (HiddenTile.Holly.Home.confirmed ((shifted x k).mp e))
    intro j g
    rw [pair,if_pos (by unfold period at *;omega)]
    exact u j g
  obtain ⟨i,f,s⟩ := (h.vertical k).mp t
  rw [show i=0 by unfold anchor period at *;omega] at s f
  exact ⟨f,s⟩

theorem Card.Admit.silent {g : Card} {p : Chart.Pair} {b : Bool}
    (a : g.Admit b p) : ∃q,g.mode.addr p=g.mode.addr q ∧ g.mode.pin q=g.bit := by
  cases b with
  | false => exact ⟨p,rfl,a.pin.trans (by simp)⟩
  | true =>
    obtain ⟨r,s⟩ := a.fresh rfl
    rw [r,s]
    exact ⟨(p.1,false),rfl,rfl⟩

theorem Valid.plate (g : Valid l c v) (h : Ready x (prog c) 0 (data c v 0)) (t : Nat) :
    Toll.plate.fires (l.movie x t) ↔ ∃k,t=anchor k ∧ mark c v (k+1)=true := by
  constructor
  · intro e
    let k := t/period
    let j := t%period
    have u : t=period*k+j := by unfold k j period;omega
    have r : j<period := by unfold j period;omega
    rw [u,l.within _ _ _ r] at e
    have a := g.visits h k
    obtain ⟨p,z,b⟩ := (g.admit (k+1)).silent
    have f := a.next.installed
    rw [data,z] at f
    have w := Carries.launch (Card.ordinary b) f
    rw [l.next] at w
    obtain ⟨d,y⟩ := localMatch a.departure w r e
    exact ⟨k,by rw [d] at u;exact u,(Mode.marked ..).mp y⟩
  rintro ⟨k,rfl,q⟩
  exact (g.screen h).shows ((Mode.marked ..).mpr q)

end Rule30.Penta.Toll.Station
