import Rule30.DoubleRelayReelStationRewriteHistory

/-! A second, distinct cyclic tag reading of the same three cells.
The middle cell indicates one or two data bits. Both data positions
are literal. The phase is encoded in this same window, so replacing
the window here can also change the phase. -/
namespace Rule30.DoubleRelay.Reel.Station.Rewrite
open Rule30.Packet (Has)
set_option Elab.async false

def alternate : CTS.Program :=
  ⟨3,by decide,fun j => if j.val=0 then [true,false] else if j.val=1 then [true] else []⟩

def Form.other : Form → CTS.Config alternate
  | .one => ⟨⟨2,by decide⟩,[false,true]⟩
  | .two => ⟨⟨1,by decide⟩,[true,false]⟩
  | .three => CTS.initial alternate [true]

def Canonical (s : Form) (z : Row) := Slot s z ∧ Has z (-69) 3 s.byte
def extract (z : Row) : CTS.Config alternate :=
  if z (-68) then
    ⟨if z (-69) then ⟨2,by decide⟩ else ⟨1,by decide⟩,[z (-67),z (-69)]⟩
  else CTS.initial alternate [z (-67)]

variable {s : Form} {x z : Row} {i : Nat}

theorem startCode (g : s.ready x i) : Canonical s (run x 154) :=
  ⟨install g,cells (Live.ready g)⟩

theorem canonical (g : Slot s z) (d : Form) : Canonical d (write d.byte z) := by
  refine ⟨reload g d,?_⟩
  intro j l
  rw [write,if_pos (by omega),show ((-69:Int)+j+69).toNat=j by omega]

theorem otherNext (s : Form) : CTS.next s.other=s.next.other := by cases s <;> rfl

theorem restore (g : Slot s z) : Canonical s.next (run z period) := by
  obtain ⟨p,x,i,b,r,rfl⟩ := g
  rw [show period=12074+154 by rfl,run_add]
  exact startCode (returned s b r)

theorem other (g : Canonical s z) : extract z=s.other := by
  have a : z (-69)=s.byte.testBit 0 := (g.2 0 (by decide)).symm
  have b : z (-68)=s.byte.testBit 1 := (g.2 1 (by decide)).symm
  have c : z (-67)=s.byte.testBit 2 := (g.2 2 (by decide)).symm
  rw [extract,a,b,c]
  cases s <;> rfl

theorem both (g : Canonical s z) (n : Nat) :
    extract (run z (period*n))=iterateSource CTS.next s.other n := by
  induction n generalizing s z with
  | zero => simpa using other g
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,run_add,iterateSource,otherNext]
    exact ih (restore g.1)

theorem otherAlarm (g : Canonical s z) (t : Nat) :
    watch z t ↔ ∃j,t=period*j+756 ∧
      (iterateSource CTS.next s.other j).tape.head?=some false := by
  rw [rawDetector g.1]
  apply exists_congr
  intro j
  rw [←both g]
  have q : Canonical (s.atStep j) (run z (period*j)) := by
    cases j with
    | zero => simpa using g
    | succ j => rw [Nat.mul_succ,run_add];exact restore (closed g.1 j)
  rw [other q]
  have a : run z (period*j) (-69)=(s.atStep j).byte.testBit 0 := (q.2 0 (by decide)).symm
  have b (p : Form) : p.byte.testBit 0=true ↔ p.other.tape.head?=some false :=
    by cases p <;> decide
  rw [a,b]

end Rule30.DoubleRelay.Reel.Station.Rewrite
