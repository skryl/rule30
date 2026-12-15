import Rule30.ForwardLoomDialObserve

/-! Arbitrarily many distinct genuine writers in the first
generated sweep. The bit is a one at phase seven and appends
another seven-bit U token. Each individual phase shift erases
the designated high parse and vetoes the stationary report. -/
namespace Rule30.SparseTag.Ratio.Dial
open ForwardLoom
open Rotor.Front.Pair.Compass.Queue.Flare
open Focus.Path (state)
open Depth (group)
open Strike (U)
open Scale (detector)

def writer (n m : Nat) := size n+7*(2*m+1)

theorem ordered (n : Nat) {i j : Nat} (h : i<j) : writer n i<writer n j := by
  unfold writer
  omega

theorem batchSize (m j : Nat) : (Focus.batch program j (stream (group m))).length≤7*m := by
  induction m generalizing j with
  | zero => exact Nat.le_refl _
  | succ m ih =>
    have a : (program.rules (Rotor.Front.Pair.Compass.Queue.phase program j)).length≤7 :=
      target.fits _
    have b : Focus.batch program j (stream (group (m+1)))=
        program.rules (Rotor.Front.Pair.Compass.Queue.phase program j)++
          Focus.batch program (j+21) (stream (group m)) := rfl
    rw [b,List.length_append]
    have := ih (j+21)
    omega

variable (n : Nat) {m : Nat}

theorem inside (l : m≤n) : size n<writer n m ∧ writer n m+1<index n := by
  have h := (Depth.factor n).1
  unfold writer index delay
  omega

theorem sourceWriter (l : m≤n) :
    ∃v,atStep n (writer n m)=atPhase 7 (true::v) ∧
      CTS.next (atStep n (writer n m))=atPhase 8 (v++token U) ∧
      writer n m+(true::v).length<index n := by
  let z := 3*(n+1)-(2*m+1)-1
  let u := stream (group (2*m+1))
  have a : group (3*(n+1))=group (2*m+1)++([U]++group z) := by
    rw [show 3*(n+1)=(2*m+1)+(1+z) by unfold z;omega,Depth.add,Depth.add 1 z]
    rfl
  let v := [false,false,false,false,false,false]++
    stream (group z++[Duel.tag false]++Depth.arm (n+1) true)
  have g : stage (3*(n+1)) (n+1)=CTS.initial program (u++true::v) := by
    unfold stage Depth.line Depth.arm
    rw [a]
    simp only [u,v,Depth.arm,List.append_assoc,stream_append]
    rfl
  have b : u.length=7*(2*m+1) := by unfold u;rw [lineSize,Depth.count]
  have p : (Focus.cfg program (Focus.address u) (true::v++Focus.batch program 0 u)).phase=(7:Phase) := by
    apply Fin.ext
    change (3*u.length)/3%14=7
    rw [b]
    omega
  have d : atStep n (writer n m)=atPhase 7 (true::(v++Focus.batch program 0 u)) := by
    change At (CTS.initial program (raw n true)) (size n+7*(2*m+1))=_
    rw [plus,(initial n).1,g,←b]
    have f := Focus.complete program u (true::v)
    exact f.trans (by
      change atPhase (Focus.cfg program (Focus.address u)
        (true::v++Focus.batch program 0 u)).phase _=_
      rw [p];rfl)
  refine ⟨_,d,by rw [d];rfl,?_⟩
  have h := (Depth.factor n).1
  have r : (Focus.batch program 0 u).length≤7*(2*m+1) := batchSize _ _
  have w : v.length=6+7*(z+1+(n+1+1)) := by
    unfold v
    simp only [Depth.arm,List.length_append,lineSize,Depth.count,List.length_cons,List.length_nil]
  rw [List.length_cons,List.length_append]
  unfold writer index delay
  unfold z at w
  omega

theorem witnesses (l : m≤n) :
    let i := writer n m
    let y := variant n i
    let c := clock n (entry n)
    let t := atTime n i
    let r := head n i+↑t
    run c.x t r=true ∧ run y t r=false ∧
    (∀j<i,∀s,Glass.read (Ruler.frame y s) (head n j)=
      Glass.read (Ruler.frame c.x s) (head n j)) ∧
    (∀k v,c.parse (observed n y i) k (true::v)=false) ∧
    detector.eventually c.x ∧ ¬detector.eventually y := by
  obtain ⟨v,g,_⟩ := sourceWriter n l
  obtain ⟨u,d⟩ := inside n l
  have h : (atStep n (writer n m)).tape=true::v := by rw [g];rfl
  obtain ⟨z,w⟩ := high n (by omega : writer n m<index n) h
  refine ⟨z,w,?_,erased n (by omega) h,?_⟩
  · intro j q s
    rw [(actual n (entry n)).1]
    exact before n (by omega) q s
  rw [(actual n (entry n)).1]
  exact alarm n u d

end Rule30.SparseTag.Ratio.Dial
