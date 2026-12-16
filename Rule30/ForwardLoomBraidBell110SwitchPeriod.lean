import Rule30.ForwardLoomBraidBell110SwitchStream

namespace Rule30.ForwardLoom.Braid.Bell110Dock.Switch
open Rule30.HiddenTile
open Pulse110 (Phase stored)
open Bell110 (Ready lap stage allowed)
open Rule30.Packet (Has agree)
open Routing.Op (LeftEq readied)
open Diagonal.Packets.Ground (right)
open Diagonal.Packets.Spatial (determines)

def Repeats (f : Feed) (n p : Nat) := 0<p ∧ ∀i,n≤i → f (i+p)=f i

variable {x : Row} {s : Phase} {f : Feed} {n p : Nat}

theorem Repeats.same (r : Repeats f n p) : supply f (n+p)=supply f n := by
  have g (k i : Nat) (l : n≤i) : build f (i+p) k=build f i k := by
    induction k generalizing i with
    | zero => rfl
    | succ k ih =>
      rw [build,build,r.2 i l,show i+p+1=i+1+p by omega,ih _ (by omega)]
  funext i
  rw [supply,supply,g _ n (by omega)]

theorem Repeats.returned (r : Repeats f n p) (g : Live x f 0 s) (i : Int)
    (l : i≤ -10-69936*↑(n+p)) :
    right x (69936*(n+p)) i=right x (69936*n) (i+↑(69936*p:Nat)) := by
  let j := i+69936*↑(n+p)+9
  have u := (g.after (n+p)).1 j (by unfold j;omega)
  have w := (g.after n).1 j (by unfold j;omega)
  rw [r.same] at u
  rw [right,right,show i+↑(69936*(n+p):Nat)= -9+j by unfold j;omega,
    show i+↑(69936*p:Nat)+↑(69936*n:Nat)= -9+j by unfold j;omega]
  rw [view] at u w
  exact u.trans w.symm

def bound (k : Nat) := 9+69936*k+2^(2*(69936*k))

theorem Repeats.exterior (r : Repeats f n p) :
    ∃a d : Nat,0<d ∧ a+d≤bound (n+p) ∧
      ∀s east,∀j : Int,j≤ -1-↑a → board f s east (j-d)=board f s east j := by
  have h := r.1
  have e := determines (d:=69936*p) (by omega)
    (t:=69936*(n+p)) (s:=69936*n) (by omega) (r.returned (initial f .high (fun _ => false)))
  obtain ⟨a,d,l,u,w⟩ := e.repeats
  refine ⟨9+69936*(n+p)+a,d,l,by unfold bound;omega,?_⟩
  intro s east j k
  have z := w j (by omega)
  rw [board,board,if_pos (by omega),if_pos (by omega)] at z ⊢
  exact z



end Rule30.ForwardLoom.Braid.Bell110Dock.Switch
