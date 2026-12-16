import Rule30.CollisionPolynomialAlarm

/-! A sensor on every partial product, including products of
arbitrary length. At that spacetime point site +8 of the trit
is the running conjunction. One literal change at this site
would change the very next trit, even with arbitrary eastern data. -/
namespace Rule30.Collision.Polynomial
open Packet Weighted Cutoff
open Cutoff.Lace (phase)
set_option maxRecDepth 3000
set_option maxHeartbeats 350000

def date (p : Poly) (u : List Bool) := duration 1 (program p)+1080*u.length
def atBit (T : Nat) (p : Poly) (u : List Bool) (v : List Op) :=
  port T+156*↑(Index.guards T)+↑(date p u)+↑(cells v)
def tailCode (v : List Bool) (n : Bool) (q : Poly) := scan v++close n++program q
def full (p : Poly) (u v : List Bool) (n : Bool) (q : Poly) : Poly :=
  p++⟨n,u++v⟩::q

theorem partition (p : Poly) (u v : List Bool) (n : Bool) (q : Poly) :
    program (full p u v n q)=(program p++scan u)++tailCode v n q := by
  simp [program,full,group,tailCode,scan,List.append_assoc]

theorem contact (T : Nat) (p : Poly) (u : List Bool) (cs : List Op) :
    let w := (program p++scan u)++cs
    let j := atBit T p u cs
    Has (run (board T w) (date p u)) j 16 (trit.state (phase (u.all id))) := by
  let w := (program p++scan u)++cs
  have h := loaded T w
  have e := Lace.peel (program p++scan u) cs h.1 (Cutoff.quiet _) h.2
  obtain ⟨r,d,c⟩ := Lace.join (program p) (scan u) 1
  rw [(timed p).1] at r d
  obtain ⟨a,b,_⟩ := multiply true u
  change result 1 (scan u)=phase (true&&u.all id) at a
  change duration 1 (scan u)=1080*u.length at b
  rw [Bool.true_and] at a
  rw [r,d,a,b,←date] at e
  have pos : Index.origin T w+↑(date p u)-↑(cells (program p++scan u))=atBit T p u cs := by
    rw [Index.origin,show cells w=cells (program p++scan u)+cells cs from
      (Lace.join _ _ 1).2.2,atBit,port,due]
    omega
  rw [pos] at e
  dsimp only
  intro i l
  rw [Cutoff.intact _ _ _ _ (by unfold atBit;omega)]
  exact e.2 i l

theorem live (T : Nat) (p : Poly) (u v : List Bool) (n : Bool) (q : Poly) :
    run (board T (program (full p u v n q))) (date p u)
      (atBit T p u (tailCode v n q)+8)=u.all id := by
  rw [partition]
  exact Lace.operand (contact T p u (tailCode v n q))

private theorem start (v : List Bool) (n : Bool) (q : Poly) :
    ∃cs,tailCode v n q=Lace.read false::cs := by
  cases v with
  | nil => cases n <;> exact ⟨_,rfl⟩
  | cons b v => exact ⟨_,rfl⟩

theorem pulse (T : Nat) (p : Poly) (u v : List Bool) (n : Bool) (q : Poly) (b : Bool) :
    let x := board T (program (full p u v n q))
    let j := atBit T p u (tailCode v n q)
    Has (run (Lace.set (run x (date p u)) j b) 216) (j-110) 16
      (trit.state (act 2 (phase b))) := by
  dsimp only
  rw [partition]
  obtain ⟨cs,f⟩ := start v n q
  rw [f]
  let w := (program p++scan u)++Lace.read false::cs
  let j := atBit T p u (Lace.read false::cs)
  have h := loaded T w
  have e := Lace.peel (program p++scan u) (Lace.read false::cs) h.1 (Cutoff.quiet _) h.2
  obtain ⟨r,d,_⟩ := Lace.join (program p) (scan u) 1
  rw [(timed p).1] at r d
  obtain ⟨a,k,_⟩ := multiply true u
  change result 1 (scan u)=phase (true&&u.all id) at a
  change duration 1 (scan u)=1080*u.length at k
  rw [Bool.true_and] at a
  rw [r,d,a,k,←date] at e
  have pos : Index.origin T w+↑(date p u)-↑(cells (program p++scan u))=j := by
    rw [Index.origin,show cells w=cells (program p++scan u)+cells (Lace.read false::cs) from
      (Lace.join _ _ 1).2.2]
    unfold j atBit port due
    omega
  rw [pos] at e
  have z := (Lace.single b e.1 (Cutoff.quiet _) e.2).2
  rw [(by decide +kernel : ∀b,12*units (Lace.read false) (phase b)=216) b,
    show width (Lace.read false)=326 by rfl,
    show j+↑(216:Nat)-↑(326:Nat)=j-110 by omega] at z
  intro i l
  refine (z i l).trans ?_
  apply light_cone
  intro t a _
  rw [Lace.set,Lace.set]
  split
  · rfl
  apply Eq.symm
  apply Cutoff.intact
  unfold j atBit at a
  unfold Index.guards at a
  have m : 326≤cells (Lace.read false::cs) := by
    rw [cells];change 326≤326+_;omega
  omega

end Rule30.Collision.Polynomial
