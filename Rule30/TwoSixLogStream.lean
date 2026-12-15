import Rule30.TwoSixLogRead

/-!
A streaming instruction. The old source digits stay on the row
while the next record is written. The physical sweep retains a
mode and one previous digit, reads the next two from the current
board, and writes a single three-bit result at a time.
-/
namespace Rule30.Two.Six.Log
open Ray (Table)
open Ray.Field (Board)

def flow (s : Board) (o : Nat) (mode : Mode) (a i : Nat) : Nat → Board
  | 0 => write s o (gate mode a 0 0)
  | k+1 =>
    let b := cell s o i
    let c := if k=0 then 0 else cell s o (i+1)
    let t := write s o (gate mode a b c)
    flow t o mode b (i+1) k

def pass {m : Nat} (p : Table m) (o : Nat) (s : Board) :=
  let z := current s o m
  let n := z.2.length
  let i := limit s o-n
  let u := select z.1 (cell s o i) (p z.1)
  flow (send s o (labels u.1)) o u.2 0 i n

variable {m o a b : Nat} {s : Board} {w xs tail : List Nat} {z : Entry m}

private theorem here (h : Holds s o (w++(b::xs)++tail)) : cell s o w.length=b := by
  rw [h.word _ (by simp),List.getElem_append_left (by simp),
    List.getElem_append_right (Nat.le_refl _)]
  simp

private theorem right (h : Holds s o (w++(b::xs)++tail)) :
    (if xs.length=0 then 0 else cell s o (w.length+1))=data xs 0 := by
  cases xs with
  | nil => rfl
  | cons c xs =>
    rw [if_neg (by simp),h.word _ (by simp),List.getElem_append_left (by simp),
      List.getElem_append_right (by omega)]
    simp [data,Nat.add_sub_cancel_left]

theorem flow_correct (h : Holds s o (w++xs++tail)) (g : Allowed xs)
    (u : a<6) (mode : Mode) :
    flow s o mode a w.length xs.length=send s o (sweep mode a xs) := by
  induction xs generalizing w tail s a with
  | nil =>
    rw [List.length_nil,flow,sweep,send_cons]
    simp only [send,List.foldl_nil]
  | cons b xs ih =>
    have l : b<6 := g 0
    let d := gate mode a b (data xs 0)
    have v : d<7 := Nat.lt_trans (bounded mode u l) (by decide)
    have p : Holds (write s o d) o ((w++[b])++xs++(tail++[d])) := by
      simpa only [List.append_assoc,List.singleton_append] using h.write v
    have f := ih p (fun j => g (j+1)) l
    rw [List.length_append,List.length_singleton] at f
    rw [List.length_cons,flow,here h,right h,sweep,send_cons]
    exact f

theorem advance (h : closed w) (g : valid z) (a : Holds s o (w++raw z)) (p : Table m) :
    pass p o s=send s o (raw (Finite.step p z)) := by
  let v := w++labels z.1
  have f : Holds s o (v++z.2) := by rw [List.append_assoc];exact a
  have first : cell s o v.length=data z.2 0 := by
    have l := g.1
    rw [f.word _ (by simp only [List.length_append];omega),
      List.getElem_append_right (Nat.le_refl _),data,
      List.getElem?_eq_getElem l,Option.getD_some]
    simp
  have curr : current s o m=z := by rw [current,a.read,recovered h g]
  let u := select z.1 (data z.2 0) (p z.1)
  have q := (f.sent (label_legal u.1)).result
  have b := flow_correct q g.2 (by decide : 0<6) u.2
  have eq : limit s o-z.2.length=v.length := by rw [f.limit];simp
  simp only [pass,curr,eq,first,Finite.step,raw,send_append]
  exact b

theorem Ready.advance (h : Ready s o z) (p : Table m) :
    pass p o s=send s o (raw (Finite.step p z)) := by
  obtain ⟨w,l,a⟩ := h.old
  exact Log.advance l h.ok a p

theorem Ready.next (h : Ready s o z) (p : Table m) :
    Ready (pass p o s) o (Finite.step p z) := by
  obtain ⟨w,l,a⟩ := h.old
  rw [h.advance]
  exact ⟨h.ok.step p,w++raw z,l.more h.ok,(a.sent (h.ok.step p).raw).result⟩

theorem Ready.sent (h : Ready s o z) (p : Table m) :
    Sent s (pass p o s) o (payload s o) (raw (Finite.step p z)) := by
  obtain ⟨w,_,a⟩ := h.old
  rw [a.read,h.advance]
  exact a.sent (h.ok.step p).raw

end Rule30.Two.Six.Log
