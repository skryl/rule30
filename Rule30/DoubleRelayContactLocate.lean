import Rule30.DoubleRelayContactProgram

/-!
An instruction-boundary row locates its own register. The first 1
seen scanning east from the fixed physical site 20 determines the
moving origin. After the terminating collision the offset is 2.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler

def distance (x : Row) (k : Nat) := Odometer.first (fun i => x (20+i)) k
def offset (x : Row) (k : Nat) : Int :=
  if distance x k=2 then 2 else -(distance x k:Int)
def center (x : Row) (k : Nat) : Row := fun j => x (j+offset x k)
def bound (r m : Nat) := 1024*(r+m)+7

variable {x : Row} {r y m k d : Nat}

theorem find (a : x (20+d)=true) (g : ∀ i : Nat, i<d → x (20+i)=false) (e : d≤k) :
    distance x k=d := by
  obtain ⟨u,v,w⟩ := Odometer.first_spec (fun i => x (20+i)) k
  change (x (20+distance x k)=false → distance x k=k) at w
  by_cases f : distance x k<d
  · have := w (g _ f)
    omega
  by_cases f : d<distance x k
  · have p : x (20+d)=false := v d f
    rw [a] at p
    contradiction
  omega

theorem Ready.locate (h : Ready x r m y) (ok : bound r m≤k) :
    distance (place x r) k=512*r ∧ center (place x r) k=x := by
  have z : distance (place x r) k=512*r := by
    apply find
    · rw [place,show 20+↑(512*r:Nat)+512*(r:Int)=aim r by unfold aim;omega,h.mark]
    · intro i hi
      apply h.gap
      · omega
      unfold aim
      omega
    unfold bound at ok
    omega
  refine ⟨z,?_⟩
  funext j
  rw [center,offset,z,if_neg (by omega),place,show j+-↑(512*r:Nat)+512*(r:Int)=j by omega]

theorem Ready.last (h : Ready x 0 m y) (ok : bound 0 m≤k) :
    distance (run (place x 0) 2) k=2 := by
  have v := h.contact.2.2
  apply find
  · exact v ⟨5,by decide⟩
  · intro i hi
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl
    · exact v ⟨3,by decide⟩
    exact v ⟨4,by decide⟩
  unfold bound at ok
  omega

theorem Ready.more (h : Ready x (r+1) m y) (ok : bound (r+1) m≤k) :
    distance (run (place x (r+1)) 2) k=512*r+510 := by
  have v := h.front.many 2 (by unfold aim;omega)
  apply find
  · rw [beforePlace,show 20+↑(512*r+510:Nat)+512*↑(r+1:Nat)-↑(2:Nat)=
      aim (r+1)-2*↑(2:Nat) by unfold aim;omega,v.one]
  · intro i hi
    rw [beforePlace,v.blank _ (by omega) (by unfold aim;omega)]
  unfold bound at ok
  omega

theorem Ready.locateExit (h : Ready x r m y) (ok : bound r m≤k) :
    distance (run (place x r) 2) k /512=r-1 ∧
    center (run (place x r) 2) k=frame x 2 := by
  have g : offset (run (place x r) 2) k=2-512*(r:Int) := by
    rw [offset]
    cases r
    · rw [h.last ok,if_pos rfl];omega
    rw [h.more ok,if_neg (by omega)];omega
  constructor
  · cases r
    · rw [h.last ok]
    rw [h.more ok];omega
  funext j
  rw [center,g,beforePlace,show j+(2-512*(r:Int))+512*(r:Int)-↑(2:Nat)=j by omega]

theorem Ready.edge (h : Ready x r m y) : Edge x (512*(2*m)+3) := by
  obtain ⟨_,u,p,_⟩ := h
  constructor
  · rw [p _ (by unfold aim;omega),u.edge.one]
  intro j hj
  rw [p _ (by unfold aim;omega),u.edge.west _ hj]

theorem Ready.bits (h : Ready x r m y) :
    low x=bit y ∧ high x=bit (y/2) ∧ (amount true (2*m)≤y ∧ y<amount true (2*m)+4) := by
  obtain ⟨_,u,p,_⟩ := h
  rw [low,high,p _ (by unfold aim;omega),p _ (by unfold aim;omega)]
  exact ⟨u.body.bits.2.1,u.body.bits.2.2,u.band⟩

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
