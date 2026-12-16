import Rule30.PentaPostPayload

/-! A fixed-size reader of ordinary literal inputs cannot even
decode the incoming payload in place, despite knowing its length.
These limits concern all raw payloads during loading. -/
namespace Rule30.Penta.Post.Literal
set_option Elab.async false

structure Reader (c : CTS.Program) (m : Nat) where
  code : List Bool → Nat → Nat
  bound : ∀x d,code x d<m
  step : ∀ ⦃x y d⦄, x.length=y.length → code x d=code y d →
    trace (seed c x) d=trace (seed c y) d → code x (d+1)=code y (d+1)

variable {c : CTS.Program} {m k D d : Nat} {x y : List Bool}

theorem Reader.forward (b : Reader c m) (h : x.length=y.length)
    (e : b.code x D=b.code y D) (l : D≤d) (u : Agree (seed c x) (seed c y) D d) :
    b.code x d=b.code y d := by
  induction d with
  | zero => simpa [show D=0 by omega] using e
  | succ d ih =>
    by_cases f : D=d+1
    · exact f ▸ e
    exact b.step h (ih (by omega) (fun i p q => u i p (by omega))) (u d (by omega) (by omega))

theorem east (p : 0<k) (cut : Nat) (b : Reader c m)
    (output : Nat → Nat → Nat → Bool → Bool) :
    ¬∀x,∀d≥cut, Inside c x d →
      output x.length d (b.code x d) (trace (seed c x) d)=run (seed c x) (d+k) ↑k := by
  intro h
  obtain ⟨x,y,D,d,g,t,l,a,f,e,u,z⟩ := clash c p cut b.code b.bound
  have q : cut≤d := by omega
  have v : Inside c x d := ⟨by omega,f⟩
  have w : Inside c y d := by unfold Inside;rw [←g];exact v
  apply z
  rw [←h x d q v,←h y d q w,g,b.forward g e l u,u _ l (Nat.le_refl d)]

theorem coincide (c : CTS.Program) (x : List Bool) (k t : Nat)
    (h : d<stop c x.length) :
    read (trace (seed c (grow x k))) (d+k) t=read (trace (seed c x)) d t := by
  rw [exact (clear _ _),exact (clear _ _),lifted c x k t h]

theorem beyond (c : CTS.Program) (x : List Bool) (k : Nat)
    (h : d<stop c x.length) :
    trace (seed c (grow x k)) (d+k)=run (seed c x) (d+k) k := by
  have y := lifted c x k (d+k) h
  rw [Int.sub_self,show ↑(d+k)-(d:Int)=↑k by omega] at y
  exact y

theorem inverse (cut T : Nat) (b : Reader c m) (mask : Nat → Nat → Nat → Bool) :
    ¬∀x,∀d≥cut, Inside c x d →
      (trace (seed c x) d ^^ mask x.length d (b.code x d))=read (trace (seed c x)) d T := by
  intro h
  let code (x : List Bool) (d : Nat) := b.code x d*m+b.code (grow x 1) (d+1)
  have bound x d : code x d<m*m := joint_small (b.bound _ _) (b.bound _ _)
  obtain ⟨x,y,D,d,g,t,l,a,f,e,u,z⟩ := clash c (k:=1) (by decide) cut code bound
  obtain ⟨startCode,endCode⟩ := joint_eq (b.bound _ _) (b.bound _ _) e
  have gx : (grow x 1).length=1+x.length := by simp [grow,Nat.add_comm]
  have gy : (grow y 1).length=1+y.length := by simp [grow,Nat.add_comm]
  have sz : (grow x 1).length=(grow y 1).length := by omega
  have eq (i : Nat) (r : D≤i) (s : i≤d) :
      trace (seed c (grow x 1)) (i+1)=trace (seed c (grow y 1)) (i+1) := by
    induction i using Nat.strongRecOn with
    | ind i ih =>
      have vx : Inside c x i := ⟨by omega,by omega⟩
      have vy : Inside c y i := by unfold Inside;rw [←g];exact vx
      have wx : Inside c (grow x 1) (i+1) := by
        unfold Inside
        rw [gx,bounds]
        unfold start
        rw [bounds] at f
        unfold start at a
        omega
      have wy : Inside c (grow y 1) (i+1) := by unfold Inside;rw [←sz];exact wx
      have same := b.forward g startCode r (fun j a' b' => u j a' (by omega))
      have next : b.code (grow x 1) (i+1)=b.code (grow y 1) (i+1) := by
        rcases Nat.eq_or_lt_of_le r with h'|v
        · rw [←h'];exact endCode
        have q := ih (i-1) (by omega) (by omega) (by omega)
        rw [Nat.sub_add_cancel (by omega : 1≤i)] at q
        have states := b.forward sz endCode (show D+1≤i by omega)
          (fun j a' b' => by
            simpa [Nat.sub_add_cancel (by omega : 1≤j)] using
              ih (j-1) (by omega) (by omega) (by omega))
        exact b.step sz states q
      have na := coincide c x 1 T vx.2
      have nc := coincide c y 1 T vy.2
      rw [←h _ _ (by omega) wx,←h _ _ (by omega) vx,next,same,g,sz,u _ r s] at na
      rw [←h _ _ (by omega) wy,←h _ _ (by omega) vy,←na,Bool.xor_left_inj] at nc
      exact nc.symm
  apply z
  have ans := eq d l (Nat.le_refl _)
  rw [beyond c x _ f,beyond c y _ (by rw [←g];exact f)] at ans
  exact ans

end Rule30.Penta.Post.Literal
