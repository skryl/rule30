import Rule30.TrackLyricWestProbeLength

/-! Read the first differing generated glyph, immediately after a zero.
Its entire sample length is fixed by the command number and the common
end address. The next waiting time records the measured glyph. -/
namespace Rule30.TrackLyric.West.Probe.Stretch
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open DoubleRelay.Bobbin.Track.Shape (table)
open Roll (children front rest)
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 1500

def observed (p : CTS.Program) (w : Word) (k n : Nat) (a : Bool) (z : List Pair) :=
  w.length<k ∧ k<n ∧ z.length=periodOf p (k-1) n false ∧
  read (measure p z)=some a ∧ reply p z=some (periodOf p k n a) ∧
  ∃r t,opening p w (k-1) r ∧ opening p w k t ∧
    let s := date p w (k-1) r
    let d := date p w k t
    z=rawData (trace p w) s (d-s) ∧ station p (trace p w) w.length d=some (0,z)

variable {p : CTS.Program} {P w u v : Word} {k n t j r : Nat} {a : Bool}

theorem afterLow (o : opening p w j r) (g : arrives p w j r) (b : w≠[])
    (e : line p w j=false::u) (f : Roll.fresh p w (j+1) n t a) :
    ∃z,observed p w (j+1) n a z := by
  obtain ⟨l,c,h,d,_⟩ := f
  have m : line p w (j+1)≠[] := by intro q;rw [q] at h;contradiction
  have x : j+1<n := by
    have := List.length_pos_iff.mpr m
    rw [Empty.tailAt] at d
    omega
  have v := step o g b e
  have y := contact o g b e
  have Y := Track.Contact.Open.unique c (Clock.advance o e)
  let s := date p w j r
  let i := date p w (j+1) t
  let Z := rawData (trace p w) s (i-s)
  have q := laterWide o g.2.1 t
  have M : measure p Z=Queue.body w+1+scale (j+1) (line p w (j+1)) :=
    measuredRank c (Nat.succ_pos _) v.2.1 q (Nat.add_sub_of_le (Nat.le_of_lt (pos q))).symm
  have U := (reading M).trans h
  have H : reply p Z=some (periodOf p (j+1) n a) := by
    rw [reply,U];exact congrArg some ((reported v.2.1 b m M a).trans (by rw [d]))
  refine ⟨Z,l,x,?_,U,H,r,t,o,c,rfl,?_⟩
  · have z : Empty.tailAt p w j=n := by
      rw [advanceTail e,show Queue.production p (3*j) false=[] by rfl,
        List.length_nil,Nat.add_zero] at d
      exact d
    have re : date p w j r+periodOf p j n false=date p w (j+1) t := by
      have f := lengthened (t:=r) e b g.2.1 rfl
      rw [reported g.2.1 b (by rw [e];simp) rfl,z] at f
      rw [Y]
      exact f
    unfold Z;rw [Nat.add_sub_cancel,rawData,List.length_map,List.length_range]
    change date p w (j+1) t-date p w j r=_
    omega
  · unfold Z i s
    rw [Y];exact y

theorem prior (P x v : Word) (a : Bool) :
    let w := Weave.input (x++a::v)
    let k := w.length+(front x).length
    0<k-1 ∧ ∃u,line (table P) w (k-1)=false::u := by
  let w := Weave.input (x++a::v)
  let f := children x++[false]
  have b : w.length+(front x).length-1=w.length+f.length := by
    rw [front,List.length_append,show [false,false].length=2 by rfl]
    unfold f
    rw [List.length_append,show [false].length=1 by rfl]
    omega
  have d : children (x++a::v)=f++false::Roll.rest a v := by
    rw [Roll.split,front,List.append_assoc]
    unfold f
    rw [List.append_assoc]
    rfl
  change 0<w.length+(front x).length-1 ∧ ∃u,line (table P) w (w.length+(front x).length-1)=false::u
  rw [b]
  constructor
  · unfold f;rw [List.length_append,show [false].length=1 by rfl];omega
  unfold w
  rw [line,Code.plus,Roll.generation,d,Code.passBy]
  exact ⟨_,rfl⟩

theorem recordAt (P u v : Word) (a : Bool) :
    let x := false::u
    let w := x++a::v
    let y := Weave.input w
    let k := y.length+(front x).length
    ∃z,observed (table P) y k (y.length+12*w.length+(Roll.moreBits P x).length) (!a) z := by
  let x := false::u
  let w := x++a::v
  let y := Weave.input w
  let k := y.length+(front x).length
  obtain ⟨t,c⟩ := Roll.writtenAt P u v a
  obtain ⟨l,z,e⟩ := prior P x v a
  have m : ∃f,y=true::f := ⟨[false,false,false,false,false,false,false]++Weave.input (u++a::v),rfl⟩
  change 0<k-1 at l
  change line (table P) y (k-1)=false::z at e
  obtain ⟨r,h⟩ := Track.Contact.opens (p:=table P) (w:=y) (n:=k-1) (by change line (table P) y (k-1)≠[];rw [e];simp)
  obtain ⟨f,b⟩ := m
  have g : arrives (table P) y (k-1) r := by rw [b] at h ⊢;exact every h l
  have j : k-1+1=k := by omega
  have q := afterLow (n:=y.length+12*w.length+(Roll.moreBits P x).length)
    (a:=!a) (t:=t) h g (by rw [b];simp) e
  rw [j] at q
  exact q c

end Rule30.TrackLyric.West.Probe.Stretch
