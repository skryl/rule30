import Rule30.HiddenFollowWanderGuard
import Rule30.HiddenFollowPathStation

/-!
Full first-report theorem for arbitrary sequences of bare read
steps and unary operations. The selected tap may be at any depth.
All cells strictly beyond the final plate remain unconstrained.
-/
namespace Rule30.HiddenFollow.Phase.Wander
open HiddenTile.Fir (view)
open Grid.Revisit.PhaseCounter.Delay.Scan (Mark before written point)
open Tally (Placed Section mark)
open Ruler (frame)
open Bridge (Arrival)

variable {x y : Row} {i j : Int} {s : State} {t u p r : Nat} {v : List Cmd}

theorem slower (d : Bool) (v : List Cmd) : time d v≤space v := by
  induction v generalizing d with
  | nil => exact Nat.le_refl _
  | cons a v ih =>
    rw [time,space]
    refine Nat.add_le_add ?_ (ih _)
    cases a with
    | bare => cases d <;> decide
    | op b => exact (by decide : 3742≤4983)

theorem shadow (h : Arrival x j p s t) (w : Placed x j p (code v++[.sample])) :
    ∃o q,Arrival x (j-↑(space v)) (p+shift v) o q ∧
      Tap.value o=value (Tap.value s) v ∧ q+mark o=t+mark s+time (Tap.value s) v ∧
      ∀ {y i u},Placed y j (p+u) (code v++[.sample]) →
        j-↑(space v)-1194≤i → i<j → u≤q →
        i+↑u+659≤j-↑(space v)+↑q+↑(mark o) → frame x u i=y i := by
  induction v generalizing j s t p with
  | nil =>
    refine ⟨s,t,by simpa [space,shift],rfl,rfl,?_⟩
    intro y i u g l e f _
    have z := w.wait (t:=u) (q:=p+u) (fun n r => h.1 n (by omega)) rfl
    rw [space] at l
    let k := (i-(j-1194)).toNat
    have p1 : Unary.Read (frame x u) j (p+u) := z.1
    have p2 : Unary.Read y j (p+u) := g.1
    rw [show i=j-1194+↑k by unfold k;omega,p1 k (by unfold k;omega),p2 k (by unfold k;omega)]
  | cons a v ih =>
    have b : code (a::v)++[.sample]=code [a]++(code v++[.sample]) := by
      rw [←List.append_assoc,←(algebra true [a] v).2.2.2.2.1]
      rfl
    rw [b] at w
    have e1 : Tally.width (code [a])=a.space := (sizes [a]).1
    have e2 : Tally.shift (code [a])=a.phase := (sizes [a]).2.1
    have z := skip w
    rw [e1,e2] at z
    obtain ⟨o,q,c,d,f⟩ := prove_step h (take w)
    obtain ⟨o',q',g,u,v1,r1⟩ := ih c z
    rw [space,shift,value,time,show j-↑(a.space+space v)=j-↑a.space-↑(space v) by omega,
      show p+(a.phase+shift v)=p+a.phase+shift v by omega,←d]
    refine ⟨o',q',g,u,by omega,?_⟩
    intro y i n z l e early gap
    rw [b] at z
    by_cases f1 : i<j-↑a.space
    · have r := skip z
      rw [e1,e2,show p+n+a.phase=p+a.phase+n by omega] at r
      exact r1 r l f1 early gap
    have t1 := slower (Tap.value o) v
    exact clear (a:=a) h (take w) (take z) (by omega) e (by omega)

theorem station (h : Arrival x j p s t) (w : Placed x j p (code v++[.sample]))
    (date : t+mark s+time (Tap.value s) v=r)
    (site : j-↑(space v)-675+↑r=i) (inside : i+16<j) :
    Path.Report x i r (value (Tap.value s) v) := by
  obtain ⟨o,q,a,d,f,z⟩ := shadow h w
  have b := skip w
  rw [(sizes v).1,(sizes v).2.1] at b
  have g := (b.1.wait a.1).rephase a.2.2
  have e : q+mark o=r := f.trans date
  have m : mark o≤514 := by cases o <;> decide
  have now : Mark (run x r) i (Tap.value o) := by
    have u := written a.2.1 g
    rw [←Ruler.add,e] at u
    intro k l
    rw [←u k l,frame,show j-↑(space v)-675+↑k+↑r=i+↑k by omega]
  have raw : run x r i=Tap.value o := by
    have l := now 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero] at l
    exact l.trans (by cases Tap.value o <;> decide)
  rw [←d]
  refine ⟨?_,?_,raw⟩
  · intro u l b1 y
    by_cases f1 : u≤q
    · have k := Tally.installed (fun _ => false) j (p+u) (code v++[.sample])
      apply dark (i:=i-↑u) k (by omega) (by rw [(sizes v).2.2];omega) b1
      intro a1 l1
      have q1 := z (u:=u) (i:=i-↑u+↑a1) k (by omega) (by omega) f1 (by omega)
      rw [←q1,frame,show i-↑u+↑a1+↑u=i+↑a1 by omega]
      exact y a1 l1
    apply before a.2.1 g (t:=u-q) (by omega) b1
    intro k g1
    rw [Tap.plane,←Ruler.add,Nat.add_sub_of_le (by omega),view,frame]
    unfold point
    rw [show j-↑(space v)-1194+(↑(519+(mark o-(u-q)):Nat)+↑k)+↑u=i+↑k by omega]
    exact y k g1
  intro c
  constructor
  · intro l
    have u := l 0 (by decide)
    rw [Int.natCast_zero,Int.add_zero,raw] at u
    exact (u.trans (by cases c <;> decide)).symm
  intro l
  rwa [l]

end Rule30.HiddenFollow.Phase.Wander
