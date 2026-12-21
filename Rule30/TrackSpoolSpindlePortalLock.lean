import Rule30.TrackSpoolSpindlePortalPacket

/-!
A live input and an arbitrary state with the same moving clock
implement the same change to the high bit, provided just the
intervening packet matches. The high bit and the whole region
beyond it may be chosen independently.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 8200
set_option maxHeartbeats 4800000

open HeadPilot (q)

def Locked (x : Row) (d : Nat) : Prop :=
  ∀t,t<d → Ruler.frame x t 0=decide (t%2=1) ∧
    (Ruler.frame x t 0 || Ruler.frame x t 1)=true

def Controls (x : Row) (j m : Nat) : Prop :=
  ∀z,q.tap (j+1)<z → z<0 → x z=q.stream (2^j*m) z

variable {x y : Row} {d j m : Nat} {a : Int}

theorem nominal (s d : Nat) : Locked (q.stream s) d := by
  intro t _
  rw [HeadPilot.reference,←Ruler.add,HeadPilot.alternating _ _ (by omega),
    HeadPilot.alternating _ _ (by omega),Bool.or_eq_true,Bool.eq_iff_iff,
    decide_eq_true_iff,decide_eq_true_iff,decide_eq_true_iff]
  omega

theorem Locked.same (u : Locked x d) (h : ∀z,z≥0 → y z=x z) : Locked y d := by
  intro t ht
  rw [Ruler.same h t _ (by omega),Ruler.same h t _ (by omega)]
  exact u t ht

theorem Locked.flip (u : Locked x d) (j : Nat) : Locked (swap j x) d :=
  u.same fun z l=>support j x z (by have := negative j;omega)

private theorem hit (u : Locked x (d+1)) (v : Locked y (d+1))
    (e : ∀z,a<z → z<0 → Ruler.frame x d z=Ruler.frame y d z)
    (z : Int) (l : a≤z) (r : z<0) :
    (Ruler.frame x d (z+1) || Ruler.frame x d (z+2))=
      (Ruler.frame y d (z+1) || Ruler.frame y d (z+2)) := by
  have p := u d (by omega)
  have q := v d (by omega)
  by_cases h : z= -1
  · rw [h,show (-1:Int)+1=0 by decide,show (-1:Int)+2=1 by decide,p.2,q.2]
  rw [e _ (by omega) (by omega)]
  by_cases h : z= -2
  · rw [h,show (-2:Int)+2=0 by decide,p.1,q.1]
  rw [e _ (by omega) (by omega)]

theorem compareAt (u : Locked x d) (v : Locked y d) (l : a<0)
    (h : ∀z,a<z → z<0 → x z=y z) :
    (∀z,a<z → z<0 → Ruler.frame x d z=Ruler.frame y d z) ∧
    Ruler.frame x d a=(x a ^^ (y a ^^ Ruler.frame y d a)) := by
  induction d with
  | zero => rw [Ruler.origin,Ruler.origin];exact ⟨h,by simp⟩
  | succ d ih =>
    have z := ih (fun t e=>u t (by omega)) (fun t e=>v t (by omega))
    constructor
    · intro k lo hi
      rw [HeadPilot.tick,HeadPilot.tick,localRule,localRule,z.1 _ lo hi,
        hit u v z.1 _ (by omega) hi]
    rw [HeadPilot.tick,HeadPilot.tick,localRule,localRule,z.2,hit u v z.1 _ (by omega) l,
      Bool.xor_assoc,Bool.xor_assoc]

theorem Controls.low (e : Controls x j m) : lo j x=decide (m%2=1) := by
  rw [lo,e _ (q.decreasing (by omega)) (by have := negative j;omega),q.active]

theorem Controls.flip (e : Controls x j m) : Controls (swap j x) j (m+1) := by
  intro z l r
  rw [swap,e _ l r,opposite _ _ _ l]

theorem Controls.run (e : Controls x j m) (u : Locked x (32*2^j)) :
    Controls (Ruler.frame x (32*2^j)) j (m+1) ∧
    hi j (Ruler.frame x (32*2^j))=(hi j x ^^ changeAt j x) := by
  have a : q.tap (j+1)<0 := by have := negative (j+1);omega
  have c := compareAt u (nominal _ _) a e
  rw [←HeadPilot.period,q.offset,←quantum] at c
  refine ⟨c.1,?_⟩
  have z := c.2
  change hi j (Ruler.frame x (32*2^j)) = (hi j x ^^ (hi j (q.stream (2^j*m)) ^^ hi j (q.stream (2^j*(m+1))))) at z
  rw [z,transition,←Bool.xor_assoc (hi j (q.stream (2^j*m))),Bool.xor_self,
    Bool.false_xor,changeAt,changeAt,e.low,lo,q.active]


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Portal
