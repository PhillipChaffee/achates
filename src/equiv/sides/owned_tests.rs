use super::*;

#[test]
fn a_definitions_values_are_split_at_the_outer_spaces() {
    let v = values("@M.f _ ⟨M.g fuel (a b)⟩ inst");
    assert_eq!(v, ["_", "⟨M.g fuel (a b)⟩", "inst"]);
    assert!(values("@M.f").is_empty());
}

#[test]
fn a_contract_with_the_world_takes_the_relations_names() {
    let binders = [
        "[M.Ext.read] (contract_read : Equiv.Host.read names cbs M.Ext.read.call inst)".to_owned(),
        "[M.Ext.abs] (contract_abs : M.Abs M.Ext.abs.call )".to_owned(),
        "[M.Ext.log]  M.Ext.log.call ".to_owned(),
    ];
    assert_eq!(
        contract(&binders, "M.Ext.read").as_deref(),
        Some("(contract_read : Equiv.Host.read wd.names wd.cbs M.Ext.read.call inst)")
    );
    assert_eq!(
        contract(&binders, "M.Ext.abs"),
        None,
        "not one of the world's"
    );
    assert_eq!(contract(&binders, "M.Ext.log"), None);
    assert_eq!(contract(&binders, "M.Ext.poll"), None);
}
