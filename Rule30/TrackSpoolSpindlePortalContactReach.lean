import Rule30.TrackSpoolSpindlePortalContactGate

/-!
Following the first possible westward effect of the emitted cell.
It gets one site farther west on each actual tick exactly while the
neighboring generated cells stay low. Once blocked, its fastest
possible route cannot recover. This compares two ordinary orbits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

namespace Contact
open HeadContact (Clear)
variable {x y : Row} {d : Nat}

def hit (x y : Row) (d : Nat) : Prop :=
  Ruler.frame x (d+1) (Signal.head d)≠Ruler.frame y (d+1) (Signal.head d)
def side (x : Row) (d : Nat) := Ruler.frame x (d+1) (Signal.side d)

theorem wake (w : ∀z,z<0 → x z=y z) (p : Signal.Ready x) (t : Nat)
    (z : Int) (l : z+2*↑t< -1) :
    Ruler.frame x (t+1) z=Ruler.frame y (t+1) z := by
  induction t generalizing z with
  | zero =>
    rw [HeadPilot.tick,HeadPilot.tick,Ruler.origin,Ruler.origin,localRule,localRule,
      ←w _ (by omega),←w _ (by omega)]
    by_cases e : z= -2
    · rw [e,show (-2:Int)+1= -1 by decide,p.2];simp
    rw [w (z+2) (by omega)]
  | succ t ih =>
    rw [HeadPilot.tick,HeadPilot.tick y,ih z (by omega),
      ih (z+1) (by omega),ih (z+2) (by omega)]

theorem leading (w : ∀z,z<0 → x z=y z) (p : Signal.Ready x) (d : Nat) :
    Ruler.frame x (d+1) (Signal.head (d+1))=Ruler.frame y (d+1) (Signal.head (d+1)) ∧
    side x d=side y d := by
  have e : ∀j,Aligned x y j := fun _ z _ l=>w z l
  exact ⟨(e _).cone _ (Int.le_refl _) (by unfold Signal.head;omega),
    wake w p d (Signal.side d) (by unfold Signal.side Signal.head;omega)⟩

theorem farther (w : ∀z,z<0 → x z=y z) (p : Signal.Ready x) (d : Nat) :
    hit x y (d+1) ↔ hit x y d ∧ side x d=false := by
  obtain ⟨u,g⟩ := leading w p d
  unfold side at g ⊢
  rw [hit,Signal.step,Signal.step,←u]
  rw [←g]
  exact (show ∀a b c d : Bool,
      (a ^^ (b || c))≠(a ^^ (b || d)) ↔ c≠d ∧ b=false by decide) _ _ _ _

theorem continues (w : ∀z,z<0 → x z=y z) (h : Signal.emitted x≠Signal.emitted y)
    (p : Signal.Ready x) (d : Nat) :
    hit x y d ↔ ∀k,k<d → side x k=false := by
  induction d with
  | zero => exact ⟨fun _ _ l=>by omega,fun _=>h⟩
  | succ d ih =>
    rw [farther w p,ih]
    refine ⟨?_,fun a=>⟨fun k l=>a k (by omega),a d (by omega)⟩⟩
    rintro ⟨u,t⟩ k l
    by_cases e : k=d
    · exact e.symm ▸ t
    exact u k (by omega)

theorem openPath (w : ∀z,z<0 → x z=y z) (h : Signal.emitted x≠Signal.emitted y)
    (r : Signal.Ready x) (c : Clear x (-2) (2*d+1)) : hit x y (d+1) :=
  (continues w h r _).2 (fun k l=>Signal.empty (d:=k) r (c.short (by omega)))

theorem blocked (w : ∀z,z<0 → x z=y z) (r : Signal.Ready x) (p : 0<d)
    (c : Clear x (-2) (2*d)) (s : x (Signal.side d)=true)
    {k : Nat} (l : d<k) : ¬hit x y k := by
  have f : side x d=true := (Signal.stored r c p).trans s
  have g : ∀i,d<i → hit x y i → side x d=false := by
    intro i
    induction i with
    | zero => intro p;omega
    | succ i ih =>
      intro u a
      rw [farther w r] at a
      by_cases t : d=i
      · exact t.symm ▸ a.2
      exact ih (by omega) a.1
  intro e
  exact Bool.noConfusion (f.symm.trans (g k l e))

end Contact

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
