import Rule30.SuccinctBalanceCheckGroups

/-! Direct construction of the reversed slot tape. The only new variable repetition count specifies blank reserve slots. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Checker
  (form)

def firstSix := tape (List.replicate 6 true) 23
def suffix := tape (List.replicate 23 false) 53

theorem spares (n : Nat) :
    tape (List.replicate (29*n+23) false) 53=
      (List.replicate n (patch false)).flatten ++ suffix := by
  induction n with
  | zero => rfl
  | succ n h =>
    have r : List.replicate (29*(n+1)+23) false=
        group false ++ List.replicate (29*n+23) false := by
      change _=List.replicate 29 false ++ _
      rw [List.replicate_append_replicate,show 29*(n+1)+23=29+(29*n+23) by omega]
    rw [r,tapeJoin,congruent (List.replicate (29*n+23) false) (q:=53) (by decide),h,List.replicate_succ,
      List.flatten_cons,List.append_assoc]
    rfl

def slots (v : Word) : Word :=
  .join (.join (.lit suffix.reverse)
     (.copies (reserve v.width) (.lit (patch false).reverse)))
    (.join (substitute patch v) (.lit firstSix.reverse))

theorem layout (v : Word) :
    (slots v).expand=(tape (form (pad (spread v.expand))) 23).reverse := by
  rw [aligned,tapeJoin,tapeJoin,congruent (spread _) (q:=53) (by decide),
    congruent (List.replicate _ false) (q:=53) (by rw [List.length_append,length,List.length_replicate];omega),
    spares,stage,Word.length,List.reverse_append,List.reverse_append,List.reverse_append]
  have h (n : Nat) :
      ((List.replicate n (patch false)).flatten).reverse=
        (List.replicate n (patch false).reverse).flatten := by
    induction n with
    | zero => rfl
    | succ n ih =>
      conv => lhs; rw [List.replicate_succ,List.flatten_cons,List.reverse_append,ih]
      rw [List.replicate_succ',List.flatten_append,List.flatten_singleton]
  rw [h,slots]
  simp only [Word.expand,reverse]
  rfl

end Rule30.Succinct.Charge.Check.Compact
