import Rule30.TrackSpoolCrossTable

/-!
Realize the table on an ordinary orbit, with an arbitrary western
extension. The prefixes return at T = 30·2^d. Read twelve ticks before
each return. Give each input symbol one physical lane.
-/
namespace Rule30.TrackSpool.Cross
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

def ribbon (r : Nat) (bs : Word) := bs.flatMap (lane r)
def time (d : Nat) := 30*2^d-12
def lower (z : Int) (r : Nat) := z-↑(pitch r)
def start (z : Int) (r : Nat) := z-↑(jump r)
def point (z : Int) (r : Nat) := start z r-35
def Fits (x : Row) (z : Int) (r : Nat) (bs : Word) :=
  view x 0 z (ribbon r bs).length=ribbon r bs
def Live (x : Row) (s : Nat) (z : Int) (p : Bool) (r : Nat) (bs : Word) :=
  Valid (border x s z 12) p ∧ view x (s+12) z (ribbon r bs).length=ribbon r bs

variable {x : Row} {s r d : Nat} {z : Int} {b p : Bool} {bs : Word}

theorem measure (r : Nat) (bs : Word) : (ribbon r bs).length=pitch r*bs.length := by
  induction bs with
  | nil => simp [ribbon]
  | cons b bs ih =>
    rw [ribbon,List.flatMap_cons,List.length_append,space,←ribbon,ih,
      List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem later (d : Nat) : time d+12=30*2^d := by
  have := Nat.two_pow_pos d
  unfold time
  omega

theorem lead (x : Row) (z : Int) (h : Front.East x z) (d : Nat) :
    border x (time d) z 12=east := by
  have g (k : Nat) (i : Int) (v : 0<i) :
      raw x (time d+k) (z+i)=decide ((2*(3+↑k)-i)%5<3) := by
    rw [raw,Window.downstream h _ _ (by omega),Pulse.travel,Pulse.base]
    apply decide_eq_decide.mpr
    have l := later d
    omega
  simp (disch:=decide) only [border,g]
  decide +kernel

theorem recalled (h : Front.East x z) {m : Nat} (l : m≤d) :
    view x (time d+12) z m=view x 0 z m := by
  have a (x : Row) (t : Nat) (i : Int) (n : Nat) : (view x t i n).length=n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => rw [view,List.length_cons,ih]
  have u : (view x 0 z m).length=m := a _ _ _ _
  have p : view x (time d+12) z (view x 0 z m).length=view x 0 z m := by
    apply see
    intro j v
    rw [u] at v
    rw [look _ _ _ _ _ v,raw,raw,later,
      show z-↑j+↑(30*2^d:Nat)=z+↑(30*2^d:Nat)-↑j by omega,
      Front.returns h _ _ (by omega)]
    simp [run]
  rwa [u] at p

theorem activate (h : Front.East x z) (f : Fits x z r bs)
    (l : pitch r*bs.length≤d) : Live x (time d) z true r bs := by
  refine ⟨Or.inl ⟨lead x z h d,rfl⟩,?_⟩
  rw [recalled h (by rwa [measure])]
  exact f

theorem split (t : Nat) (a : view x t z (ribbon r (b::bs)).length=ribbon r (b::bs)) :
    view x t z (pitch r)=lane r b ∧
    view x t (lower z r) (ribbon r bs).length=ribbon r bs := by
  rw [ribbon,List.flatMap_cons,List.length_append,space,collect] at a
  have len (x : Row) (t : Nat) (i : Int) (m : Nat) : (view x t i m).length=m := by
    induction m generalizing i with
    | zero => rfl
    | succ m ih => rw [view,List.length_cons,ih]
  exact List.append_inj a (by rw [len,space])

theorem pass (h : Live x s z p r (b::bs)) :
    Live x s (lower z r) (next p b) r bs ∧
    view x s z (pitch r)=front (border x s z 12) p r ++
      (localWord p b ++ fill (display p b) r) := by
  obtain ⟨a,t⟩ := split _ h.2
  have e := block x s z 12 (pitch r)
  rw [a,process h.1] at e
  exact ⟨⟨Or.inr ⟨p,b,(congrArg Prod.fst e).symm,rfl⟩,t⟩,(congrArg Prod.snd e).symm⟩

end Rule30.TrackSpool.Cross
