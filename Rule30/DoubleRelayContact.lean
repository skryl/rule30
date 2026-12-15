import Rule30.DoubleRelayJointResult

/-!
An independent X counter approaches the reloading Y adder. Each
512-tick passage removes one 1024-ray blank gap. At zero the marker
reaches the controller. No upper boundary is needed beyond 48 sites
of the marker itself.
-/
namespace Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
open Ruler Packet Plan.Packed

def shard : Nat := 0x6606c34737b
def aim (r : Nat) : Int := 20+1024*(r:Int)
def place (x : Row) (r : Nat) : Row := fun j => x (j+512*(r:Int))
def packet (r y : Nat) : Row := fun j =>
  if j<aim r then line true y j else shard.testBit (j-aim r).toNat
def seed (r y : Nat) := place (packet r y) r
def Before (x u : Row) (b : Int) := ∀ j<b, x j=u j
def Ready (x : Row) (r m y : Nat) :=
  ∃ u, Installed u true (2*m) y ∧ Before x u (aim r) ∧ Has x (aim r) 48 shard

variable {x u : Row} {r y m : Nat} {b : Int}

theorem Before.flow (a : Before x u b) (t : Nat) :
    Before (frame x t) (frame u t) (b-2*(t:Int)) := by
  intro i hi
  exact light_cone (fun j _ hj => a _ (by omega))

theorem beforePlace (x : Row) (r t : Nat) (j : Int) :
    run (place x r) t j=frame x t (j+512*(r:Int)-t) := by
  rw [frame,Int.sub_add_cancel]
  have e := Recurrent.translate x t (-(512*(r:Int))) j
  simp only [Int.sub_neg] at e
  exact e

theorem go (x : Row) (r : Nat) :
    run (place x (r+1)) 512=place (frame x 512) r := by
  funext j
  rw [beforePlace,place]
  congr 1
  omega

theorem prepared (r y : Nat) : Ready (packet r y) r (4*(y/4)) y := by
  refine ⟨line true y,Machine.prepared _ _,fun j hj => if_pos hj,?_⟩
  intro i hi
  rw [packet,if_neg (by omega),show (aim r+↑i-aim r).toNat=i by omega]

theorem finite (r y : Nat) (j : Int)
    (out : j< -512*(r:Int)-4096*↑(y/4:Nat)-3 ∨ 512*(r:Int)+68≤j) :
    seed r y j=false := by
  rw [seed,place,packet]
  unfold aim
  rcases out with h | h
  · rw [if_pos (by omega),line,if_neg (by omega),decide_eq_false (by omega)]
  rw [if_neg (by omega)]
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show shard<2^48 by decide) (Nat.pow_le_pow_right (by decide) (by omega))

theorem Ready.gap (h : Ready x r m y) : ∀ j, 20≤j → j<aim r → x j=false := by
  obtain ⟨u,w,e,_⟩ := h
  intro j p v
  exact (e j v).trans (w.body.blank j p)

theorem Ready.mark (h : Ready x r m y) : x (aim r)=true := by
  obtain ⟨_,_,_,p⟩ := h
  simpa using (p 0 (by decide)).symm

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
private theorem returns : agree 48 (evolve (join 1 1024 0 shard) 512) shard=true := by
  decide +kernel

theorem Ready.marker (h : Ready x (r+1) m y) :
    Has (frame x 512) (aim r) 48 shard := by
  have z : Has x (aim r) 1024 0 := by
    intro i hi
    rw [Nat.zero_testBit,h.gap _ (by unfold aim;omega) (by unfold aim;omega)]
  obtain ⟨_,_,_,p⟩ := h
  rw [show aim (r+1)=aim r+↑(1024:Nat) by unfold aim;omega] at p
  have s := ((z.append p).after (m:=48) 512 (by decide)).replace (by decide) returns
  intro i hi
  rw [s i hi,frame]
  congr 1
  omega

theorem Ready.step (h : Ready x (r+1) m y) :
    Ready (frame x 512) r (m+1) (y+1) := by
  have t := h.marker
  obtain ⟨u,a,b,_⟩ := h
  refine ⟨frame u 512,a.cycle 1,?_,t⟩
  intro j hj
  exact b.flow 512 j (by unfold aim at *;omega)

theorem Ready.iter (h : Ready x r m y) (i : Nat) (le : i≤r) :
    Ready (frame x (512*i)) (r-i) (m+i) (y+i) := by
  induction i with
  | zero => simpa [Ruler.origin] using h
  | succ i ih =>
    have s := ih (by omega)
    rw [show r-i=r-(i+1)+1 by omega] at s
    rw [Nat.mul_succ,Ruler.add,Nat.add_succ,Nat.add_succ y]
    exact s.step

end Rule30.Two.SignedRelay.Restore.Orbit.Joint.Machine.Contact
