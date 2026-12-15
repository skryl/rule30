import Rule30.CompassBellApertureSevenCollision

namespace Rule30.Watched.Control.Seven.Edge
open FeedRail

theorem transmit {s : Row} {k : Nat}
    (h : ∀ i : Int,i≤0 → s i=wall 0 i)
    (e : journey k (capture s (38+7*k))=true) (n : Nat) :
    First (shift (15*n) s) (7*k+70*n) := by
  let m := 38+7*k+70*n
  have a : Match (capture s m) (capture s (38+7*k)) (38+7*k) := by
    intro i l;rw [captured _ _ i (by unfold m;omega),captured _ _ i l]
  obtain ⟨z,u,g⟩ := journey_ok a e
  have b := (transport n g).completes (u.delayed n)
  rw [shiftTrain] at b
  apply localFirst (m:=m) _ (by unfold m;omega) b
  intro i l
  rw [shift,shift,row]
  by_cases t : i-↑(15*n:Nat)≤0
  · rw [left _ _ t,h _ t]
  obtain ⟨j,v⟩ : ∃ j : Nat,i-↑(15*n:Nat)=1+↑j := ⟨(i-↑(15*n:Nat)-1).toNat,by omega⟩
  rw [v,right,captured _ _ _ (by omega)]

def near (n : Nat) : Int := 15*n+152
def far (n : Nat) : Int := 15*n+182

def pairRow (n : Nat) (a b : Bool) :=
  let y := if a then flip (wall 0) (near n) else wall 0
  if b then flip y (far n) else y

theorem collision (n : Nat) : pairRow n true true=shift (15*n) together := by
  funext i
  simp only [pairRow,if_true,shift,together,dot,near,far,flip,wall]
  rw [show (i-↑(15*n:Nat))%15=i%15 by omega]
  simp only [show i-↑(15*n:Nat)=182 ↔ i=15*↑n+182 by omega,
    show i-↑(15*n:Nat)=15*↑(10:Nat)+2 ↔ i=15*↑n+152 by omega]

theorem firstNear (n : Nat) : First (pairRow n true false) (1771+70*n) := by
  have t := trigger (n+5)
  rw [dot,show (15*↑(n+5+5:Nat)+2:Int)=near n by unfold near;omega,
    show 1421+70*(n+5)=1771+70*n by omega] at t
  exact t

theorem firstFar (n : Nat) : First (pairRow n false true) (1911+70*n) := by
  have t := trigger (n+7)
  rw [dot,show (15*↑(n+7+5:Nat)+2:Int)=far n by unfold far;omega,
    show 1421+70*(n+7)=1911+70*n by omega] at t
  exact t

theorem firstBoth (n : Nat) : First (pairRow n true true) (3549+70*n) := by
  rw [collision]
  apply transmit (k:=507) _ collided
  intro i l
  rw [together,dot,flip,if_neg (by omega),flip,if_neg (by omega)]

def cutoff (n : Nat) := 1911+70*n

theorem xorBy (n : Nat) (a b : Bool) :
    (∃ t≤cutoff n,alarm.fires (run (pairRow n a b) t)) ↔ a≠b := by
  cases a <;> cases b
  · exact iff_of_false (fun ⟨i,_,u⟩ => silent ⟨i,u⟩) (fun h => h rfl)
  · exact iff_of_true ⟨_,Nat.le_refl _,(firstFar n).1⟩ (by decide)
  · exact iff_of_true ⟨1771+70*n,by unfold cutoff;omega,(firstNear n).1⟩ (by decide)
  exact iff_of_false (fun ⟨i,l,u⟩ =>
    (firstBoth n).2 i (by unfold cutoff at l;omega) u) (fun h => h rfl)

end Rule30.Watched.Control.Seven.Edge
