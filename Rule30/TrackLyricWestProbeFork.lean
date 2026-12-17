import Rule30.TrackLyricWestProbeLate

/-! Equal-length inputs, opposite generated choices. The two clocks
have the same current end address and zero countdown. The physical
windows differ and all their samples are later than input exhaustion. -/
namespace Rule30.TrackLyric.West.Probe.Roll
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Shape (table)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1700

def contrary (p : CTS.Program) (w v : Word) :=
  w.length=v.length ∧ ∃k n t r a b,
    fresh p w k n t a ∧ fresh p v k n r b ∧ a≠b ∧
    slice p (trace p w) t n≠slice p (trace p v) r n

theorem writtenAt (P u v : Word) (a : Bool) :
    let x := false::u
    let w := x++a::v
    let y := Weave.input w
    let k := y.length+(front x).length
    ∃t,fresh (table P) y k (y.length+12*w.length+(moreBits P x).length) t (!a) := by
  let x := false::u
  let w := x++a::v
  let y := Weave.input w
  let k := y.length+(front x).length
  let p := table P
  have g : line p y k=rest a v++moreBits P x := generated P x v a
  have c : (line p y k).head?=some (!a) := by rw [g];rfl
  have e : Empty.tailAt p y k=y.length+12*w.length+(moreBits P x).length := by
    rw [Empty.tailAt,g,List.length_append,rest,List.length_append,count,
      show (payload a).length=10 by rfl]
    unfold k w
    rw [front,List.length_append,count,List.length_append,List.length_cons,
      show [false,false].length=2 by rfl,show (a::v).length=v.length+1 by rfl]
    omega
  have d : Empty.tailAt p y y.length+3≤Empty.tailAt p y k := by
    rw [e,Empty.tailAt,show line p y y.length=children w from original P w,count]
    have h : 8≤(moreBits P x).length := gap P u
    omega
  have r : y.length<k := by unfold k;rw [front,List.length_append];simp
  have z : line p y k≠[] := by intro l;rw [l] at c;contradiction
  obtain ⟨t,o⟩ := Track.Contact.opens (p:=p) (w:=y) (n:=k) z
  change ∃t,fresh p y k _ t (!a)
  refine ⟨t,?_⟩
  rw [←e]
  have m : ∃f,y=true::f :=
    ⟨[false,false,false,false,false,false,false]++Weave.input (u++a::v),rfl⟩
  obtain ⟨f,h⟩ := m
  rw [h] at o r d c ⊢
  exact useAt o r d c

theorem differ {w v : Word} (l : w.length=v.length) (e : w≠v) :
    ∃u a b x y,w=u++a::x ∧ v=u++b::y ∧ a≠b := by
  induction w generalizing v with
  | nil => exact False.elim (e (List.length_eq_zero_iff.mp l.symm).symm)
  | cons a w ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      by_cases h : a=b
      · subst b
        obtain ⟨u,c,d,x,y,rfl,rfl,g⟩ :=
          ih (Nat.succ.inj l) (fun d => e (congrArg (a::·) d))
        exact ⟨a::u,c,d,x,y,rfl,rfl,g⟩
      exact ⟨[],a,b,w,v,rfl,rfl,h⟩

theorem fork (P : Word) {w v : Word} (l : w.length=v.length) (e : w≠v) :
    contrary (table P) (Weave.input (false::w)) (Weave.input (false::v)) := by
  have m : (false::w).length=(false::v).length := congrArg Nat.succ l
  have y : (Weave.input (false::w)).length=(Weave.input (false::v)).length := by
    rw [Weave.length,Weave.length,m]
  obtain ⟨u,a,b,c,d,rfl,rfl,g⟩ := differ l e
  obtain ⟨t,h⟩ := writtenAt P u c a
  obtain ⟨r,f⟩ := writtenAt P u d b
  rw [List.cons_append] at h f
  rw [←y,←m] at f
  have j : (!a)≠(!b) := by cases a <;> cases b <;> first | contradiction | decide
  refine ⟨y,_,_,t,r,_,_,h,f,j,?_⟩
  intro equal
  have q := h.2.2.2.2.2.2
  have o := f.2.2.2.2.2.2
  rw [equal,o] at q
  exact j (Option.some.inj q.symm)

end Rule30.TrackLyric.West.Probe.Roll
