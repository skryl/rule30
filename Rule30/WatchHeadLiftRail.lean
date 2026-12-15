import Rule30.WatchHeadLiftCheck

/-! One ordinary 30-ray band, its incoming and outgoing control
pairs, and the quantitative implication in each direction. -/
namespace Rule30.HeadLift
open Packet Plan.Packed Ruler

private def block : Nat → Nat
  | 0 => 0xc904885
  | 1 => 0x2bfc7ee6
  | 2 => 0x1403411d
  | 3 => 0x3b02b1d2
  | 4 => 0x4c34d2f
  | 5 => 0x7b2baf0
  | 6 => 0x44f450c
  | 7 => 0x3778b6cb
  | 8 => 0x2886c93c
  | 9 => 0x16e53fe3
  | 10 => 0x391ee01a
  | 11 => 0x7d11815
  | 12 => 0x242dd61a
  | 13 => 0x1f322995
  | 14 => 0x30efb77a
  | _ => 0

def belt (s : Nat) := block (s%15)
def line (s : Nat) := join 1 30 (belt s) (belt (s+1))

def Laid (x : Row) (j : Int) (s : Nat) := Has x j 38 (line s)

def Quiet (x : Row) (j : Int) (s t : Nat) :=
  ∀ r<t,Rail (frame x r) j (s+r)

def Onset (x : Row) (j : Int) (s t : Nat) :=
  Quiet x j s t ∧ ¬Rail (frame x t) j (s+t)

variable {x : Row} {j : Int} {s t : Nat}

theorem beltMod (s : Nat) : belt (s%15)=belt s := by simp [belt]
theorem beltAdd (s k : Nat) : belt (s%15+k)=belt (s+k) := by
  unfold belt
  rw [show (s%15+k)%15=(s+k)%15 by omega]

theorem lineMod (s : Nat) : line (s%15)=line s := by rw [line,line,beltMod,beltAdd]
theorem beatAdd (s k : Nat) : beat (s%15+k)=beat (s+k) := by
  unfold beat
  rw [show (s%15+k)%15=(s+k)%15 by omega]
theorem driveAdd (s k : Nat) : drive (s%15+k)=drive (s+k) := by
  unfold drive
  rw [show (s%15+k)%15=(s+k)%15 by omega]

theorem Laid.low (h : Laid x j s) : Has x j 30 (belt s) := by
  have e : ∀ i : Fin 15,agree 30 (line i.val) (belt i.val)=true := by decide +kernel
  have a := e ⟨s%15, by omega⟩
  dsimp only at a
  rw [lineMod,beltMod] at a
  exact Has.replace h (by decide : 30≤38) a

theorem Laid.first (h : Laid x j s) :
    ∃ i,1324≤i ∧ i<1384 ∧ Cert.Here x j s i := by
  have e : ∀ k : Fin 15,
      let i := Cert.start k.val
      1324≤i ∧ i<1384 ∧ Cert.phase i=k.val ∧ Cert.width i=37 ∧
        agree 37 (line k.val >>> 1) (Cert.cells i)=true := by decide +kernel
  have a := e ⟨s%15,by omega⟩
  dsimp only at a
  rw [lineMod] at a
  refine ⟨_,a.1,a.2.1,a.2.2.1,?_⟩
  have u : Has x (j+1) 37 (line s >>> 1) := by
    intro k l
    rw [Nat.testBit_shiftRight,h _ (by omega),show j+↑(1+k:Nat)=j+1+↑k by omega]
  rw [a.2.2.2.1]
  exact u.replace (Nat.le_refl _) a.2.2.2.2

theorem noEscape (h : Laid x j s) (r : Nat)
    (q : Quiet x j s (r+47)) :
    ∃ i,1324≤i ∧ i<1384 ∧ Cert.Here (frame x r) j (s+r) i := by
  induction r with
  | zero => rw [origin,Nat.add_zero];exact h.first
  | succ r ih =>
    obtain ⟨i,l,b,e⟩ := ih (fun k a => q k (by omega))
    obtain ⟨n,w,a,_⟩ := Cert.next (Cert.correct l b e).2 e
    by_cases m : n<1324
    · exfalso
      have d := (Cert.criteria w).1.2.2.2
      apply Cert.impossible m a
      intro u v
      rw [←add,←add,←Nat.add_assoc r 1 u,show s+r+1+u=s+(r+1+u) by omega]
      exact q (r+1+u) (by omega)
    rw [add,←Nat.add_assoc]
    exact ⟨_,by omega,w,a⟩

theorem inverse (h : Laid x j s) (q : Quiet x j s (t+47)) :
    Rail (frame x t) (j+30) (s+1+t) := by
  obtain ⟨i,l,b,e⟩ := noEscape h t q
  rw [show s+1+t=s+t+1 by omega]
  exact (Cert.correct l b e).1

theorem boundary (h : Has x j 30 (belt s)) (a : Rail x (j+30) (s+1)) :
    Has (frame x 1) j 30 (belt (s+1)) := by
  let f (k : Nat) := x (j+30+↑k)
  let m := pack f 2
  have tail : Has x (j+↑(30:Nat)) 2 m := by
    intro i u
    simp [m,f,pack_bit,u]
  have e : ∀ k : Fin 15,∀ v : Fin 4,
      v.val.testBit 0=beat (k.val+1) →
      (v.val.testBit 0 || v.val.testBit 1)=drive (k.val+1) →
      agree 30 (evolve (join 1 30 (belt k.val) v.val) 1) (belt (k.val+1))=true := by
    decide +kernel
  have u := e ⟨s%15,by omega⟩ ⟨m,pack_lt _ 2⟩
  dsimp only at u
  rw [beatAdd,driveAdd,beltMod,beltAdd] at u
  apply (Quad.Glider.after (h.append tail) 1 (m:=30) (by decide)).replace (Nat.le_refl _)
  apply u
  · rw [tail 0 (by decide)];simpa using a.1
  · rw [tail 0 (by decide),tail 1 (by decide)];simpa using a.2

theorem copy (h : Laid x j s) (q : Quiet x (j+30) (s+1) t) :
    Has (frame x t) j 30 (belt (s+t)) := by
  induction t with
  | zero => rw [origin,Nat.add_zero];exact h.low
  | succ t ih =>
    have a := q t (by omega)
    rw [show s+1+t=s+t+1 by omega] at a
    rw [add,←Nat.add_assoc]
    exact boundary (ih (fun k l => q k (by omega))) a

theorem guard (h : Has x j 30 (belt s)) (r : Nat) (l : r<15) :
    Rail (frame x r) j (s+r) := by
  have e : ∀ k t : Fin 15,
      let z := evolve (belt k.val) t.val
      z.testBit 0=beat (k.val+t.val) ∧
      (z.testBit 0 || z.testBit 1)=drive (k.val+t.val) := by decide +kernel
  have a := e ⟨s%15,by omega⟩ ⟨r,l⟩
  dsimp only at a
  have w := Quad.Glider.after h r (m:=2) (by omega)
  rw [beltMod,beatAdd,driveAdd,w 0 (by decide),w 1 (by decide)] at a
  simpa only [Rail,Int.natCast_zero,Int.add_zero,Int.natCast_one] using a

theorem forward (h : Laid x j s) (q : Quiet x (j+30) (s+1) t) :
    Quiet x j s (t+15) := by
  intro r l
  let v := min t r
  have a : Quiet x (j+30) (s+1) v := fun k u => q k (by unfold v at *;omega)
  have e := guard (copy h a) (r-v) (by unfold v;omega)
  rw [←add,Nat.add_assoc,show v+(r-v)=r by unfold v;omega] at e
  exact e

theorem first (a : ¬Quiet x j s t) : ∃ r<t,Onset x j s r := by
  induction t with
  | zero => exact False.elim (a (fun k l => by omega))
  | succ t ih =>
    by_cases q : Quiet x j s t
    · refine ⟨t,by omega,q,fun e => a ?_⟩
      intro k l
      by_cases u : k=t
      · rw [u];exact e
      exact q k (by omega)
    obtain ⟨r,l,e⟩ := ih q
    exact ⟨r,by omega,e⟩

theorem pass (h : Laid x j s) (q : Onset x (j+30) (s+1) t) :
    ∃ r,t+15≤r ∧ r≤t+46 ∧ Onset x j s r := by
  obtain ⟨r,l,e⟩ := first (fun a => q.2 (inverse h a))
  have g : ¬r<t+15 := fun m => e.2 (forward h q.1 _ m)
  exact ⟨r,by omega,by omega,e⟩

end Rule30.HeadLift
