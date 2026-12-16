import Rule30.ForwardLoomBobbinFifo

/-! A finite alphabet of rewrites. A round scans one prefix and
then the rest, carrying one bit. The output prefix can rotate to
the end. In a broadcast round a distinguished final letter
determines the incoming bit for the whole scan. -/
namespace Rule30.Penta

structure Controller (α : Type) where
  ok : Bool → α → Bool
  move : Bool → α → Bool
  output : Bool → α → List α
  wrap : α → Bool
  last : α → Bool

variable {α : Type}

def Legal (c : Controller α) :=
  ∀a,c.ok false a=true → c.ok true a=true →
    c.move false a=false ∧ c.move true a=true ∧ c.last a=false

inductive Scan (c : Controller α) (wrapped : Bool) : Bool → List α → Bool → List α → Prop
  | nil (q) : Scan c wrapped q [] q []
  | cons {a q w t z}
      (hw : c.wrap a=wrapped) (hr : c.last a=false) (hv : c.ok q a=true)
      (rest : Scan c wrapped (c.move q a) w t z) :
      Scan c wrapped q (a::w) t (c.output q a++z)

variable {c : Controller α} {q t k wrapped : Bool} {a b x y : List α}

theorem Scan.append (pre : Scan c wrapped q a k x) (post : Scan c wrapped k b t y) :
    Scan c wrapped q (a++b) t (x++y) := by
  induction pre with
  | nil => exact post
  | cons hw hr hv rest ih =>
    rw [List.cons_append,List.append_assoc]
    exact .cons hw hr hv (ih post)

inductive Cycle (c : Controller α) : List α → List α → Prop
  | plain {a k x b y}
      (pre : Scan c true false a k x)
      (post : Scan c false k b false y) :
      Cycle c (a++b) (y++x)
  | global {a k x b y q e}
      (pre : Scan c true q a k x)
      (post : Scan c false k b q y)
      (he : c.last e=true) (hv : c.ok q e=true) :
      Cycle c (a++b++[e]) (y++c.output q e++x)

inductive Reaches (c : Controller α) : List α → List α → Prop
  | refl (a) : Reaches c a a
  | step {a b z} (first : Cycle c a b) (rest : Reaches c b z) :
      Reaches c a z

theorem Reaches.one (h : Cycle c a b) : Reaches c a b :=
  .step h (.refl _)

theorem Reaches.trans (h : Reaches c a b) (g : Reaches c b x) : Reaches c a x := by
  induction h with
  | refl => exact g
  | step first _ ih => exact .step first (ih g)

end Rule30.Penta
