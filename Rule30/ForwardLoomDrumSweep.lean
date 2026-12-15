import Rule30.ForwardLoomDrumSource

/-! Both sweeps are ordinary CTS steps. In particular the tested
tokens live in the generated second sweep. -/
namespace Rule30.ForwardLoom.Drum.Source

set_option maxRecDepth 32000
set_option maxHeartbeats 2000000

theorem head_emit (a b : Bool) :
    emit 0 (head a b)=blanks (front a b) ++ sentinel := by
  cases a <;> cases b <;> decide +kernel

theorem raw_emit (c : Bool) : emit 0 (raw c)=token c := by
  cases c <;> decide +kernel

theorem raw_pass (w : Tape) : emit 0 (w.flatMap raw)=w.flatMap token := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons,join,raw_emit,
      congr_emit (p:=0+(raw c).length) (q:=0) (by rw [show (raw c).length=20 by rfl]),ih,List.flatMap_cons]

theorem first_state (a b : Bool) (w : Tape) :
    state a b w (first w)=cfg 0 (second a b w) := by
  have g := sweep 0 (tape a b w) []
  rw [List.append_nil,length,List.nil_append,
    congr_cfg (q:=0) (by unfold first;omega : (0+first w)%20=0%20)] at g
  rw [state,g,tape,join,head_emit,congr_emit (p:=0+(head a b).length) (q:=0) (by rw [show (head a b).length=20 by rfl]),
    raw_pass,List.append_assoc]
  rfl

theorem head_state (a b : Bool) (w : Tape) :
    state a b w (first w+front a b)=cfg (front a b) (sentinel ++ w.flatMap token) := by
  rw [state,add,←state,first_state,second,skip,Nat.zero_add]

theorem token_emit (b c : Bool) :
    emit (front (!b) b) (token c)=records (141+hit b c) := by
  cases b <;> cases c <;> decide +kernel

theorem anchor_emit (b : Bool) :
    emit (front (!b) b) sentinel=records 14 := by
  cases b <;> decide +kernel

def created (b : Bool) (w : Tape) := 141*w.length+count b w

theorem created_eq (b : Bool) (w : Tape) : loads b w=14+created b w := by
  unfold loads created;omega

theorem tokens_emit (b : Bool) (w : Tape) :
    emit (front (!b) b) (w.flatMap token)=records (created b w) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    rw [List.flatMap_cons,join,token_emit,
      congr_emit (p:=front (!b) b+(token c).length) (q:=front (!b) b)
        (by rw [show (token c).length=20 by rfl];omega),ih,join_records]
    congr 1
    rw [created,created,count,List.length_cons];omega

theorem equal_emit (b : Bool) (w : Tape) :
    emit (front b b) (w.flatMap token)=[] := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    have e : emit (front b b) (token c)=[] := by cases b <;> cases c <;> decide +kernel
    rw [List.flatMap_cons,join,e,
      congr_emit (p:=front b b+(token c).length) (q:=front b b)
        (by rw [show (token c).length=20 by rfl];omega),ih]
    rfl

theorem part (a b : Bool) (u v : Tape) :
    state a b (u++v) (start a b (u++v)+20*u.length)=
      cfg (front a b) (v.flatMap token ++
        (emit (front a b) sentinel ++ emit (front a b) (u.flatMap token))) := by
  let p := front a b
  let w := sentinel ++ u.flatMap token
  have d : w.length=20+20*u.length := by
    rw [show w=sentinel ++ u.flatMap token by rfl,List.length_append,length_token]
    rfl
  have g := sweep p w (v.flatMap token)
  rw [d,congr_cfg (p:=p+(20+20*u.length)) (q:=p) (by omega)] at g
  unfold w at g
  rw [join,congr_emit (p:=p+sentinel.length) (q:=p)
      (by rw [show sentinel.length=20 by rfl];omega),List.append_assoc] at g
  rw [start,Nat.add_assoc (first (u++v)+front a b),state,add,←state,head_state,
    List.flatMap_append]
  exact g

theorem active (b : Bool) (u v : Tape) :
    state (!b) b (u++v) (start (!b) b (u++v)+20*u.length)=
      cfg (front (!b) b) (v.flatMap token ++ records (loads b u)) := by
  rw [part,anchor_emit,tokens_emit,join_records,created_eq]

theorem stored (b : Bool) (w : Tape) :
    state (!b) b w (total (!b) b w)=cfg (front (!b) b) (records (loads b w)) := by
  have z := active b w []
  rw [List.append_nil,List.flatMap_nil,List.nil_append] at z
  exact z

theorem renewed (b : Bool) (w : Tape) :
    state b b w (total b b w)=cfg 0 sentinel := by
  have z := part b b w []
  have e : emit (front b b) sentinel=sentinel := by cases b <;> decide +kernel
  rw [List.append_nil,List.flatMap_nil,List.nil_append,e,equal_emit,List.append_nil,
    congr_cfg (p:=front b b) (q:=0) (by cases b <;> decide)] at z
  exact z

end Rule30.ForwardLoom.Drum.Source
