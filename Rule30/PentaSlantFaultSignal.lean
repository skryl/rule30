import Rule30.PentaSlantFaultTape

/-! A one-site change at the actual read of a generated high
alters both source continuation and physical alarm on unbounded
ties. No change occurs in the ordinary orbit. -/
namespace Rule30.Penta.Slant
open HiddenTile
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

def fault (z : Row) (j : Int) (t s : Nat) :=
  if s<t then run z s else run (change z t (j+↑t+197)) (s-t)

theorem highCut {z : Row} {w : Word} {j : Int} {i n t : Nat}
    (h : Contact z w j i n false true t) :
    read (run z t) (j+↑t) (outAt false)=[true,false,false] ∧
    read (fault z j t t) (j+↑t) (outAt false)=[false,false,false] ∧
    fault z j t t (j+↑t+204)=true := by
  have g := h.printed
  have a := h.valid.2
  change run z t (j+↑t+204)=true at a
  refine ⟨g,?_⟩
  change [run z t (j+↑t+197),run z t (j+↑t+198),run z t (j+↑t+199)]=
    [true,false,false] at g
  simp only [List.cons.injEq] at g
  rw [fault,if_neg (by omega),Nat.sub_self,run]
  change [change z t _ (j+↑t+197),change z t _ (j+↑t+198),change z t _ (j+↑t+199)]=
    [false,false,false] ∧ _
  simp only [change,if_pos,if_neg (show j+↑t+198≠j+↑t+197 by omega),
    if_neg (show j+↑t+199≠j+↑t+197 by omega),if_neg (show j+↑t+204≠j+↑t+197 by omega),
    a,g.1,g.2.1,g.2.2.1]
  exact ⟨rfl,trivial⟩

theorem allCuts (p s r : Word) (a : (p++true::s).count true=r.count true) (l : 42≤r.length) :
    let z := device (p++true::s) r
    let w := input (p++true::s) r
    let n := p.length+1+s.length+r.length
    let u := lead n++p
    let v := s++r.map (!·)
    let j := laneAt r.length u v
    let t := release u
    Contact z w j p.length n false true t ∧
    ¬Balance.detector.eventually z ∧
    Balance.detector.fires (fault z j t (t+runout r.length v)) := by
  dsimp only
  refine ⟨(westField p true s r).toContact,?_,?_⟩
  · rw [onePulse];omega
  have e := total (p++true::s) r
  have d : (bits (p++true::s) r).count true=r.length := by omega
  simp only [bits,padLength,List.append_assoc,List.cons_append] at d
  rw [leftSlot,fault,if_neg (by omega),Nat.add_sub_cancel_left]
  exact pulse _ _ _ l (by rwa [List.append_assoc])

theorem splitTwo (u : Word) (l : 2≤u.count true) :
    ∃p s,u=p++true::s ∧ p.count true=1 := by
  have h : ∀(v : Word) (n : Nat), n<v.count true → ∃p s,v=p++true::s ∧ p.count true=n := by
    intro v
    induction v with
    | nil => simp
    | cons b v ih =>
      intro n h
      cases b with
      | false =>
        simp at h
        obtain ⟨p,s,e,g⟩ := ih n h
        exact ⟨false::p,s,by rw [e];rfl,by simp [g]⟩
      | true =>
        cases n with
        | zero => exact ⟨[],v,rfl,rfl⟩
        | succ n =>
          simp at h
          obtain ⟨p,s,e,g⟩ := ih n h
          exact ⟨true::p,s,by rw [e];rfl,by simp [g]⟩
  exact h u 1 l

theorem causal (u v : Word) (a : u.count true=v.count true) (l : 2≤u.count true)
    (c : 41≤u.length+v.length) :
    let w := word u v
    let z := row u v
    Returns w ∧ ¬Balance.detector.eventually z ∧ erased w (w.length+3) ∧
    ∃ i j t, i<u.length ∧ Contact z w j i (frames u v) false true t ∧
      address w i=w.length+3 ∧
      read (run z t) (j+↑t) (outAt false)=[true,false,false] ∧
      read (fault z j t t) (j+↑t) (outAt false)=[false,false,false] ∧
      fault z j t t (j+↑t+204)=true ∧
      ∃s,Balance.detector.fires (fault z j t s) := by
  have neg : ¬Balance.detector.eventually (row u v) := by rw [fixed,padded];omega
  refine ⟨(repeated u v).mp neg,neg,secondHigh _ _ (by rw [score,score,a]) (by rw [score];omega),?_⟩
  obtain ⟨p,s,e,g⟩ := splitTwo u l
  let r := pad u.length v
  let t := pad u.length s
  have b : pad u.length u=p++true::t := by
    rw [show pad u.length u=pad u.length (p++true::s) by rw [←e],padSplit]
  have h := allCuts p t r (by rw [←b,score];unfold r;rw [score,a]) (by
    unfold r pad;rw [List.length_append,List.length_replicate];omega)
  obtain ⟨f,_,m⟩ := h
  obtain ⟨o,d,y⟩ := highCut f
  dsimp only [word,row,frames]
  rw [b,padLength]
  refine ⟨p.length,_,_,by rw [e,padLength];omega,f,?_,o,d,y,_,m⟩
  rw [westAddress,g]

end Rule30.Penta.Slant
